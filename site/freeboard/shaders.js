import { scuff } from './fluid.js';

export const vertex = `#version 300 es
layout(location=0) in vec3 position;
layout(location=1) in vec3 colour;
layout(location=2) in float material;
uniform vec4 view;
uniform vec2 scale;
uniform vec4 move;
out vec3 p, tint;
flat out int kind;
void main(){
  float c=cos(move.w),s=sin(move.w);
  p=vec3(mat2(c,s,-s,c)*position.xy,position.z)+move.xyz;
  vec3 d=p-vec3(5.,2.5,.67);
  float side=dot(view.xy,d.xy), along=dot(vec2(-view.y,view.x),d.xy);
  gl_Position=vec4(side*scale.x,(view.w*d.z-view.z*along)*scale.y,
                   -(view.z*d.z+view.w*along)*.007,1.);
  kind=int(material+.5);
  tint=colour;
}`;

export const fragment = `#version 300 es
precision highp float;
in vec3 p, tint;
flat in int kind;
out vec4 outColor;
uniform sampler2D tank,wet,dye;
uniform bool traced;
uniform vec4 view;
uniform vec3 ring;
uniform vec2 pixels;
uniform float clock, crest, level;

float hash(vec2 a){
  vec3 q=fract(vec3(a.xyx)*vec3(.1031,.1030,.0973));
  q+=dot(q,q.yzx+33.33);
  return fract((q.x+q.y)*q.z);
}
float box(vec2 a){return length(max(abs(a)-vec2(5.28,2.78),0.));}
vec3 world(){
  vec2 a=p.xy-vec2(5.,2.5);
  float d=box(a);
  float sun=box(a-vec2(.74,-.08));
  float contact=.21*exp(-12.*d)+.12*exp(-2.6*d);
  float shade=.155*(1.-smoothstep(.0,.6,sun))+.045*exp(-sun*sun*.75);
  float r=length(p.xy-ring.xy);
  contact+=.29*exp(-pow(abs(r-.35)*10.,2.))*exp(-6.*max(.0,ring.z-.1));
  shade+=.13*exp(-pow(abs(length(p.xy-ring.xy-vec2(.065,0.))-.35)*5.,2.));
  vec3 dry=vec3(.969,.957,.922)-vec3(.92,.83,.68)*(shade+contact)
            +(hash(gl_FragCoord.xy)-.5)*.009;
  vec2 st=(p.xy+4.)/vec2(18.,13.);
  float h=texture(wet,st).r;
  // The deck is visible through the shallow film. Use the local
  // wetting front for glints, so a settled puddle also stops moving.
  vec2 slope=vec2(dFdx(h),dFdy(h));
  float deep=smoothstep(.05,.84,h);
  vec3 film=dry*mix(vec3(.74,.90,.94),vec3(.40,.73,.83),deep);
  float glint=smoothstep(.012,.048,dot(slope,vec2(-.65,-1.)));
  float edge=1.-smoothstep(.07,.17,h);
  film*=1.-.13*edge;
  film=mix(film,vec3(.94,.99,1.),.36*glint*edge);
  return mix(dry,film,smoothstep(.057,.105,h));
}
float joint(vec2 st, float width){
  vec2 d=abs(fract(st+.5)-.5);
  vec2 aa=clamp(fwidth(st)*.54,vec2(.002),vec2(.22));
  vec2 line=1.-smoothstep(vec2(width)-aa,vec2(width)+aa,d);
  return max(line.x,line.y);
}
vec3 shell(){
  bool end=p.x>10.27;
  float h=crest-p.z, u=end?p.y:p.x;
  vec2 st=vec2((u+.28)*(end?22./5.56:42./10.56),(h-.14)*8.);
  float tile=hash(floor(st))-.5;
  vec3 col=vec3(.918,.939,.896)+.044*tile;
  float seam=joint(st, .018);
  if(st.y<1. || (st.y>=1.5 && st.y<2.)){
    col=vec3(.055,.37,.51)+tile*vec3(.05,.14,.16);
    if(st.y>=1.5)col=vec3(.17,.68,.77)+.1*tile;
    col=mix(col,vec3(.65,.80,.78),.38*seam);
  }else {
    col-=vec3(.12,.11,.09)*seam;
  }
  if(p.z<.105)col=vec3(.49,.59,.59);
  col*=1.-.32*exp(-max(0.,h-.13)*24.)-.21*exp(-p.z*4.);
  return col*(end?vec3(.76,.80,.85):vec3(1.,.998,.97));
}
vec3 basin(vec3 N){
  bool floorTile=abs(N.z)>.5;
  vec2 uv=floorTile?p.xy:vec2(abs(N.x)>.5?p.y:p.x,level-p.z+.175);
  vec2 st=uv*4.;
  float hairWidth=max(.005,fwidth(p.x));
  float r=hash(floor(st));
  vec3 tile=vec3(.59,.901,.967)+.045*(r-.5);
  if(!floorTile && st.y>=1. && st.y<2.) tile=vec3(.055,.455,.707)+.07*(r-.5);
  if(floorTile) {
    // A shallow scuff in the glaze, confined to its mixing cell.
    vec2 d=(p.xy-vec2(${scuff.x},${scuff.y}))/${scuff.width};
    float wear=length(vec2(d.x+.36*d.y,1.65*d.y));
    tile=mix(tile,vec3(.86,.96,.93),.73*(1.-smoothstep(.19,.46,wear)));
    float y=abs(p.y-2.5);
    if((abs(y-1.25)<.094 && abs(p.x-5.)<4.) ||
       (abs(y-1.25)<.5 && abs(abs(p.x-5.)-4.)<.095))
      tile=vec3(.15,.59,.758);
  } else if(p.y<.001) {
    // Hairline in the wall glaze above the scuff. The wall stays sealed.
    float z=p.z-.07;
    float crack=p.x-${scuff.x}+.32*z-.7*max(z-.038,0.)+.5*max(z-.062,0.);
    float line=(1.-smoothstep(0.,hairWidth,abs(crack)))*(1.-smoothstep(.065,.09,z));
    tile*=1.-.32*line*(.005/hairWidth);
  }
  tile=mix(tile,vec3(.37,.706,.811),joint(st,.017)*.77);
  float edge=min(min(p.x,10.-p.x),min(p.y,5.-p.y));
  float ao=floorTile ? .17*exp(-edge*3.) : .11+.16*exp(-p.z*3.);
  if(floorTile)ao+=.14*(1.-smoothstep(.56,.82,p.x));
  return tile-vec3(1.,.58,.4)*ao;
}
vec3 water(vec3 n){
  // The opaque pass supplies the tile and rail image under each triangle.
  vec2 slope=vec2(dot(n.xy,view.xy),dot(n.xy,vec2(-view.y,view.x)));
  float edge=min(min(p.x,10.-p.x),min(p.y,5.-p.y));
  vec2 offset=clamp(vec2(slope.x,-slope.y),-.18,.18)*.14*vec2(pixels.y/pixels.x,1.);
  vec2 uv=gl_FragCoord.xy/pixels;
  vec3 below=texture(tank,uv+offset*(.20+.80*smoothstep(0.,.48,edge))).rgb;
  float depth=max(.1,p.z);
  vec2 current=tint.yz;
  float speed=length(current);
  // The light on the floor can drift. White traces at the surface
  // have their own positions, integrated on the water clock.
  float caustic=sin(3.1*p.x+sin(p.y*4.+clock*.6)+clock*.51)
               +cos(3.8*p.y+sin(p.x*5.-clock*.31));
  float bright=clamp(.45-.58*slope.x*5.+.3*slope.y*8.+.14*caustic,0.,1.);
  float shallow=smoothstep(-.15,2.6,p.y-.16*p.x);
  vec3 base=mix(vec3(.005,.36,.79),vec3(.0,.834,.925),bright*.46+.47*shallow);
  base+=vec3(.005,.015,.021)*caustic;
  base+=vec3(.28,.51,.37)*(below-vec3(.55,.86,.93))*exp(.45*(1.-depth));
  base*=1.-.14*exp(-edge*6.);
  // Two strips of sky, broken up by each flat triangle normal.
  float a=p.x+.54*p.y+1.2*sin(p.y*1.25+clock*.15);
  float band=exp(-pow(abs((a-3.4)*.41),2.))+.52*exp(-pow(abs((a-10.)*.64),2.));
  float light=dot(slope,vec2(-.58,.82));
  float glow=smoothstep(.013,.078,light+.025*band);
  float glint=smoothstep(.046,.075,light+.027*band)*(1.-.83*smoothstep(.08,.17,light));
  float height=p.z-level;
  base+=clamp(height*2.4,-.27,.33)*vec3(.16,.54,.36);
  float sky=smoothstep(-.060,.046,height);
  base=mix(base,vec3(.53,1.,1.),(.11+.21*sky)*glow+.105*band);
  base=mix(base,vec3(.95,1.,1.),glint*(.09+.63*sky)*(.23+.64*band));
  // Let a ridge catch a thin stripe of light. Shade the steep face
  // alongside it so moving material remains distinct from reflected sky.
  float steep=smoothstep(.055,.38,length(slope));
  base=mix(base,vec3(.015,.27,.65),.24*steep);
  base=mix(base,vec3(.38,.97,1.),smoothstep(.1,.35,height)*.32);
  float moving=smoothstep(.04,.6,speed);
  base+=moving*vec3(.01,.045,.035)*caustic;
  // A high face climbing the coping catches light at the point
  // of impact. A retreating crest loses that extra reflection.
  float toward=min(p.x,10.-p.x)<min(p.y,5.-p.y)
      ? (p.x<5.?-current.x:current.x) : (p.y<2.5?-current.y:current.y);
  float impact=(1.-smoothstep(.02,.34,edge))*smoothstep(.09,.27,height)
      *smoothstep(.12,.62,toward/(edge+.026));
  base=mix(base,vec3(.86,1.,1.),.82*impact);
  float bend=smoothstep(.18,.75,tint.x);
  base=mix(base,vec3(.27,1.,.99),.4*bend);
  base=mix(base,vec3(.87,1.,1.),.8*smoothstep(.50,.92,tint.x));
  float mark=traced ? texture(dye,p.xy/vec2(10.,5.)).r : 0.;
  base=mix(base,vec3(.98,1.,1.),smoothstep(.0,.61,mark));
  return base;
}
void main(){
  vec3 n=normalize(cross(dFdx(p),dFdy(p)));
  vec3 col=tint;
  if(kind==1)col=world();
  if(kind==2)col=shell();
  if(kind==3)col=basin(n);
  if(kind==4){
    vec3 eye=vec3(-view.y*view.w,view.x*view.w,view.z);
    float r=reflect(-eye,n).z;
    col=mix(vec3(.17,.245,.29),vec3(.79,.88,.92),smoothstep(-.62,.28,r));
    col+=.32*step(.57,r)-.25*step(.90,r);
  }
  if(kind==5)col=water(n);
  if(kind==6){
    vec2 uv=gl_FragCoord.xy/pixels;
    vec3 behind=texture(tank,uv+vec2(.015,-.018)*(tint.x-.48)).rgb;
    vec3 sheet=mix(vec3(.018,.46,.78),vec3(.45,.98,1.),tint.x);
    col=mix(behind*vec3(.5,.78,.98),sheet,.48);
    col=mix(col,vec3(.96,1.,1.),clamp(tint.y+.6*smoothstep(.62,.79,tint.x),0.,1.));
  }
  outColor=vec4(col,1.);
}`;
