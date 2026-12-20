// Adjacent slices of the same 3D lattice occupy the red and green channels.
// Sample in object space so rotation reveals no seam or change of scale.
uniform sampler2D lattice;

float noise3(vec3 p) {
    vec3 cell = floor(p);
    vec3 f = fract(p);
    f = f * f * (3.0 - 2.0 * f);
    vec2 uv = cell.xy + vec2(37., 17.) * cell.z + f.xy;
    vec2 levels = texture2D(lattice, (uv + .5) / 256.).rg;
    return mix(levels.x, levels.y, f.z);
}
