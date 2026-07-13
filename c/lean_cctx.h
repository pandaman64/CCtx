#pragma once
#include <lean/lean.h>
#include <stdint.h>

LEAN_EXPORT void lean_initialize_cctx(void);

LEAN_EXPORT lean_object * lean_cctx_empty(void);

/*
 * mkN: build a constructor context from denotation `f`.
 * Non-hole fields and `tag`/`holeIdx` are still passed for calling-convention
 * compatibility with the Lean `@[extern]` decls; the runtime discards them and
 * evaluates `f(sentinel)` so Lean allocates the real constructor layout
 * (including unboxed scalar siblings). The hole must be a boxed field.
 * The final `f` is also the Lean denotation used by the kernel via `⟨f⟩`.
 */
LEAN_EXPORT lean_object * lean_cctx_mk1(uint8_t tag, size_t holeIdx, lean_object * f);
LEAN_EXPORT lean_object * lean_cctx_mk2(uint8_t tag, lean_object * x0, size_t holeIdx,
                                        lean_object * f);
LEAN_EXPORT lean_object * lean_cctx_mk3(uint8_t tag, lean_object * x0, lean_object * x1,
                                        size_t holeIdx, lean_object * f);
LEAN_EXPORT lean_object * lean_cctx_mk4(uint8_t tag, lean_object * x0, lean_object * x1,
                                        lean_object * x2, size_t holeIdx, lean_object * f);
LEAN_EXPORT lean_object * lean_cctx_mk5(uint8_t tag, lean_object * x0, lean_object * x1,
                                        lean_object * x2, lean_object * x3, size_t holeIdx,
                                        lean_object * f);
LEAN_EXPORT lean_object * lean_cctx_mk6(uint8_t tag, lean_object * x0, lean_object * x1,
                                        lean_object * x2, lean_object * x3, lean_object * x4,
                                        size_t holeIdx, lean_object * f);
LEAN_EXPORT lean_object * lean_cctx_mk7(uint8_t tag, lean_object * x0, lean_object * x1,
                                        lean_object * x2, lean_object * x3, lean_object * x4,
                                        lean_object * x5, size_t holeIdx, lean_object * f);
LEAN_EXPORT lean_object * lean_cctx_mk8(uint8_t tag, lean_object * x0, lean_object * x1,
                                        lean_object * x2, lean_object * x3, lean_object * x4,
                                        lean_object * x5, lean_object * x6, size_t holeIdx,
                                        lean_object * f);

LEAN_EXPORT lean_object * lean_cctx_apply(lean_object * c, lean_object * child);
LEAN_EXPORT lean_object * lean_cctx_compose(lean_object * c1, lean_object * c2);

/* Test helper: bump res RC so apply takes the shared/copy path, without leaking. */
LEAN_EXPORT lean_object * lean_cctx_test_share_apply(lean_object * c, lean_object * child);
