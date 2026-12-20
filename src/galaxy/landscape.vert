uniform float unit;
attribute vec3 relief;
varying vec3 sampleAt;
varying vec3 inView;
varying vec3 upward;
varying vec4 clip;
varying vec3 heights;

void main() {
    heights = relief;
    sampleAt = position;
    upward = normalize(normalMatrix * normal);
    inView = (modelViewMatrix * vec4(unit * position, 1.)).xyz;
    clip = projectionMatrix * vec4(inView, 1.);
    gl_Position = clip;
}
