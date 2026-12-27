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
uniform sampler2D tank,wet;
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
  if(h<.035)return dry;
  float edge=.085+.022*sin(p.x*27.5+p.y*17.)+.012*cos(p.y*50.);
  float glint=smoothstep(.75,.83,sin(p.x*20.+p.y*26.+clock*.55)*sin(p.y*17.+p.x*5.));
  vec3 mirror=mix(dry*vec3(.44,.79,.88),vec3(.08,.66,.86),.66*h);
  mirror+=.26*smoothstep(.09,.18,h)*vec3(.33,.62,.68);
  mirror=mix(mirror,vec3(.94,1.,1.),.83*glint+.33*(1.-smoothstep(edge+.03,edge+.06,h)));
  return mix(dry,mirror,smoothstep(edge-.014,edge+.014,h));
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
  float r=hash(floor(st));
  vec3 tile=vec3(.59,.901,.967)+.045*(r-.5);
  if(!floorTile && st.y>=1. && st.y<2.) tile=vec3(.055,.455,.707)+.07*(r-.5);
  if(floorTile) {
    float y=abs(p.y-2.5);
    if((abs(y-1.25)<.094 && abs(p.x-5.)<4.) ||
       (abs(y-1.25)<.5 && abs(abs(p.x-5.)-4.)<.095))
      tile=vec3(.15,.59,.758);
  }
  tile=mix(tile,vec3(.37,.706,.811),joint(st,.017)*.77);
  float edge=min(min(p.x,10.-p.x),min(p.y,5.-p.y));
  float ao=floorTile ? .17*exp(-edge*3.) : .11+.16*exp(-p.z*3.);
  if(floorTile)ao+=.14*(1.-smoothstep(.56,.82,p.x));
  return tile-vec3(1.,.58,.4)*ao;
}
// Short, overlapping backtraces along the local current. Fade each
// reflection out before restarting its trace so it cannot stretch forever.
vec2 reflections(vec2 q){
  float caustic=sin(3.1*q.x+sin(q.y*4.+clock*.6)+clock*.51)
              +cos(3.8*q.y+sin(q.x*5.-clock*.31));
  vec2 cell=vec2(q.x*2.9+q.y*.63,q.y*3.4-q.x*.7);
  float seed=hash(floor(cell));
  vec2 local=fract(cell)-.5-.48*(vec2(seed,fract(seed*43.1))-.5);
  float shard=abs(local.x+.37*local.y)+abs(local.y)*2.3;
  float shine=(1.-smoothstep(.09,.19,shard))*smoothstep(.18,1.2,caustic+seed-.3);
  return vec2(caustic,shine);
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
  float phase=fract(.8*clock);
  vec2 flow=mix(reflections(p.xy-1.25*phase*current),
                reflections(p.xy-1.25*fract(phase+.5)*current),
                abs(2.*phase-1.));
  float caustic=flow.x;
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
  base=mix(base,vec3(.53,1.,1.),.38*glow+.12*band);
  base=mix(base,vec3(.95,1.,1.),glint*(.16+.76*band));
  float height=p.z-level;
  base+=clamp(height*2.4,-.27,.33)*vec3(.16,.54,.36);
  base=mix(base,vec3(.73,.99,1.),smoothstep(.12,.38,height)*.48);
  float moving=smoothstep(.04,.6,speed);
  base+=moving*vec3(.01,.045,.035)*caustic;
  base=mix(base,vec3(.87,1.,1.),.84*moving*flow.y);
  base=mix(base,vec3(.95,1.,1.),tint.x);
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
    col=mix(vec3(.016,.39,.825),vec3(.21,.96,1.),tint.x);
    col=mix(col,vec3(.96,1.,1.),tint.y+.37*step(.8,tint.x));
  }
  outColor=vec4(col,1.);
}`;
