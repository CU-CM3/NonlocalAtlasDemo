uniform sampler2D street;
uniform float amount;
uniform float radius;
uniform vec2 extent;
varying vec2 at;

// Turn and shear successive cloud layers. The tip of a plume travels
// faster than its base as the camera passes through the cloud bank.
float cloud(vec2 q) {
    const mat3 turn = mat3(
         .36, -.48,  .80,
         .80,  .60,  .00,
        -.48,  .64,  .60
    );
    vec3 p = vec3(q * (5.3-2.8*amount) + vec2(3.,11.), 2.6+.55*amount);
    float base = noise3(p);
    p = turn * (2.04*p + vec3(base,-base,.48*base));
    float fold = noise3(p);
    p = turn * (2.09*p) + vec3(fold,-.3*base,amount*.24);
    float vapor = base + .53*fold + .31*noise3(p);
    p = turn * (2.15*p);
    vapor += .19*noise3(p);
    p = turn * (2.01*p);
    vapor += .1*noise3(p) + .065*noise3(turn*(2.11*p));
    return smoothstep(.53,1.65,vapor);
}

// The center follows the chosen roof. High, broken mist near the edge
// of the field of view masks the change from the sphere to the street grid.
void main() {
    vec2 screen = (at - vec2(.5,.514)) * extent;
    float span = min(extent.x, extent.y);
    vec2 q = screen / span;
    float r = length(q);
    float vapor = cloud(q);
    // Leave the roof clear. Denser clouds conceal neighboring districts
    // where the same sites can occupy different rows on the two maps.
    vec2 center = screen / max(radius,.045*span);
    center.y *= center.y > 0. ? .82 : 1.;
    float edge = smoothstep(.99,1.74,length(center)+.39*(vapor-.5));
    float wave = clamp(.61-vapor*.61-.57*r,-.56,.54);
    float t = amount + 1.4 * amount * (1.-amount) * wave;
    float weight = smoothstep(.414,.586,t);
    float haze = edge * (1.-smoothstep(.096,.31+.17*vapor,abs(.5-t)));
    vec4 ground = sRGBTransferEOTF(texture2D(street,at));
    vec3 mist = mix(vec3(.014,.045,.092), vec3(.31,.45,.56), vapor*vapor);
    float lightward = 1. - .28*q.x + .17*q.y;
    float ridge = smoothstep(.18,.42, length(vec2(dFdx(vapor),dFdy(vapor))) * span * .016);
    mist *= clamp(lightward,.5,1.6) * (.87 + .36*ridge);
    float opacity = weight + (1.-weight) * haze;
    vec3 light = ground.rgb * weight * (1.-haze) + mist * haze;
    gl_FragColor = vec4(light / max(.0001,opacity), opacity);
    #include <colorspace_fragment>
}
