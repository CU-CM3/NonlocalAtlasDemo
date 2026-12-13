<script setup>
import { computed, onBeforeUnmount, onMounted, ref } from 'vue';
import { relationDirection, relationTypes } from '../paper-relations.js';
import { linkHref } from '../router/index.js';

const { bundle, papers } = defineProps( {
    bundle: { type: Object, required: true },
    papers: { type: Map, required: true },
} );
const emit = defineEmits( [ 'close', 'open-connection', 'open-group' ] );
const dialog = ref( null );
const groupPair = computed( () => bundle.first && bundle.second && bundle.first !== bundle.second );
const rows = computed( () =>
    bundle.links.map( ( link ) => ( {
        link,
        from: papers.get( link.from ),
        to: papers.get( link.to ),
        relation: relationTypes[ link.type ],
    } ) ),
);

onMounted( () => dialog.value.showModal() );
onBeforeUnmount( () => dialog.value.close() );

// A drag that starts inside the list and ends outside must leave the dialog open.
let pressedBackdrop = false;
function onBackdrop( event ) {
    if ( event.target !== dialog.value ) return false;
    const { left, right, top, bottom } = dialog.value.getBoundingClientRect();
    return (
        event.clientX < left ||
        event.clientX > right ||
        event.clientY < top ||
        event.clientY > bottom
    );
}
</script>

<template>
    <Teleport to="body">
        <dialog
            ref="dialog"
            class="connection-bundle"
            aria-labelledby="bundle-title"
            @cancel.prevent="emit( 'close' )"
            @keydown.esc.stop
            @pointerdown="pressedBackdrop = onBackdrop( $event )"
            @click="pressedBackdrop && onBackdrop( $event ) && emit( 'close' )"
        >
            <header>
                <div>
                    <h2 id="bundle-title">
                        {{ rows.length }} {{ rows.length === 1 ? 'connection' : 'connections' }}
                    </h2>
                    <p v-if="groupPair">
                        {{ bundle.first }} {{ bundle.directed ? '→' : '·' }} {{ bundle.second }}
                    </p>
                </div>
                <button type="button" autofocus @click="emit( 'close' )">Close</button>
            </header>
            <ul>
                <li v-for="{ link, from, to, relation } in rows" :key="link.id">
                    <a
                        :href="linkHref( link.id )"
                        :data-bundle-link="link.id"
                        @click.left.exact.prevent="emit( 'open-connection', link )"
                    >
                        <span :title="from.title">
                            {{ from.shortTitle || from.mapLabel || from.title }}
                            <small>{{ from.year }}</small>
                        </span>
                        <span class="relation">
                            <svg
                                width="32"
                                height="12"
                                viewBox="0 0 32 12"
                                :stroke="relation.color"
                                fill="none"
                                stroke-width="2"
                                aria-hidden="true"
                            >
                                <path d="M1 6H31" />
                                <path v-if="relation.directed" d="M25 1L30 6L25 11" />
                            </svg>
                            {{ relationDirection( link, link.from ) }}
                        </span>
                        <span :title="to.title">
                            {{ to.shortTitle || to.mapLabel || to.title }}
                            <small>{{ to.year }}</small>
                        </span>
                        <span class="chevron" aria-hidden="true">›</span>
                    </a>
                </li>
            </ul>
            <footer v-if="groupPair && bundle.group !== false">
                <button type="button" @click="emit( 'open-group' )">Open group details</button>
            </footer>
        </dialog>
    </Teleport>
</template>

<style scoped>
dialog {
    width: min(44rem, calc(100% - 24px));
    max-height: min(44rem, 85dvh);
    padding: 0;
    overflow: hidden;
    color: var(--atlas-ink);
    background: #fff;
    border: 1px solid var(--line);
    border-radius: 14px;
    box-shadow: 0 16px 60px #102c2333;
    font-size: 14px;
    line-height: 1.4;
}
dialog[open] {
    display: flex;
    flex-direction: column;
}
dialog::backdrop {
    background: #25292d52;
}
header,
footer {
    padding: 14px var(--panel-inset);
}
header {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 12px;
    border-bottom: 1px solid var(--line);
}
h2 {
    margin: 0;
    font:
        500 25px/1.2 Georgia,
        serif;
}
p {
    margin: 4px 0 0;
    color: var(--atlas-muted);
}
ul {
    margin: 0;
    padding: 0;
    list-style: none;
    overflow-y: auto;
    overscroll-behavior: contain;
}
li + li,
footer {
    border-top: 1px solid var(--line);
}
a {
    display: grid;
    grid-template-columns: 1fr 8rem 1fr auto;
    gap: 12px;
    align-items: center;
    padding: 14px var(--panel-inset);
    text-decoration: none;
    overflow-wrap: anywhere;
    font-weight: 600;
}
a:hover,
a:focus-visible {
    background: var(--soft);
    outline-offset: -3px;
}
small,
.relation {
    display: block;
    color: var(--atlas-muted);
    font-size: 12px;
    font-weight: 400;
}
.relation {
    text-align: center;
}
svg {
    display: block;
    margin: 0 auto 4px;
}
.chevron {
    font-size: 20px;
    font-weight: 400;
}
footer {
    text-align: right;
}
footer button {
    color: var(--green);
    font-weight: 600;
}
@media (max-width: 34rem) {
    a {
        grid-template-columns: 1fr auto;
        gap: 6px 10px;
    }
    .chevron {
        grid-area: 1 / 2 / 4;
    }
    small {
        display: inline;
        margin-left: 4px;
    }
    .relation {
        display: flex;
        align-items: center;
        gap: 4px;
    }
    svg {
        width: 18px;
        margin: 0;
        transform: rotate(90deg);
    }
}
</style>
