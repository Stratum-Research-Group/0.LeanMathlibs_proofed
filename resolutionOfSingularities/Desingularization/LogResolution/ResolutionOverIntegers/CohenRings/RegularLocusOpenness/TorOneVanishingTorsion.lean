import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.TensorSubmoduleInjectivity
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Finiteness.Basic
open TensorProduct LinearMap

universe u w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.LocalFlatnessCriterion

variable {A : Type u} [CommRing A] {M : Type w} [AddCommGroup M] [Module A M]
variable {I : Ideal A} [hF : Module.Flat (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M))]

theorem torOneVanishing_quotient_of_le (hT : Function.Injective (I.subtype.rTensor M)) (J : Ideal A) (hIleJ : I ≤ J) :
    TorOneVanishing A M (A ⧸ J) :=
  torOneVanishing_of_presentation J.subtype J.mkQ (Submodule.mkQ_surjective J) (LinearMap.exact_subtype_mkQ J)
    (rTensor_subtype_injective_of_le hT J hIleJ)

theorem torOneVanishing_of_finite_of_smul_eq_zero (hT : Function.Injective (I.subtype.rTensor M)) :
    ∀ (k : ℕ) (N : Type u) [AddCommGroup N] [Module A N], (∀ a ∈ I, ∀ n : N, a • n = 0) →
      ∀ s : Fin k → N, Submodule.span A (Set.range s) = ⊤ → TorOneVanishing A M N := by
  intro k
  induction k with
  | zero =>
    intro N _ _ _ s hs
    rw [Set.range_eq_empty s, Submodule.span_empty] at hs
    have : Subsingleton N := ⟨fun x y => by
      have hx : x ∈ (⊥ : Submodule A N) := hs ▸ Submodule.mem_top
      have hy : y ∈ (⊥ : Submodule A N) := hs ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at hx hy
      rw [hx, hy]⟩
    exact torOneVanishing_of_subsingleton
  | succ k ih =>
    intro N _ _ hN s hs
    let N' : Submodule A N := Submodule.span A {s 0}
    have hN' : TorOneVanishing A M N' :=
      torOneVanishing_of_linearEquiv (Ideal.quotTorsionOfEquivSpanSingleton A N (s 0))
        (torOneVanishing_quotient_of_le hT _ (fun a ha => (Ideal.mem_torsionOf_iff (s 0) a).mpr (hN a ha _)))
    have hN'' : TorOneVanishing A M (N ⧸ N') := by
      refine ih (N ⧸ N') (fun a ha n => ?_) (fun i => N'.mkQ (s i.succ)) ?_
      · induction n using Submodule.Quotient.induction_on with
        | H x => rw [← Submodule.Quotient.mk_smul, hN a ha, Submodule.Quotient.mk_zero]
      · rw [eq_top_iff]
        rintro y -
        obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective N' y
        have hn : n ∈ Submodule.span A (Set.range s) := hs ▸ Submodule.mem_top
        rw [← Fin.cons_self_tail s, Fin.range_cons, Submodule.span_insert] at hn
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hn
        have : N'.mkQ b ∈ Submodule.map N'.mkQ (Submodule.span A (Set.range (Fin.tail s))) :=
          Submodule.mem_map_of_mem hb
        rw [Submodule.map_span, ← Set.range_comp] at this
        have ha0 : N'.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero N').mpr (by simpa [N'] using ha)
        rw [map_add, ha0, zero_add]
        exact this
    exact torOneVanishing_of_exact N'.subtype N'.mkQ N'.injective_subtype (Submodule.mkQ_surjective _)
      (LinearMap.exact_subtype_mkQ N') hN' hN''

theorem torOneVanishing_of_pow_smul_eq_zero [IsNoetherianRing A] (hT : Function.Injective (I.subtype.rTensor M)) :
    ∀ (n : ℕ) (N : Type u) [AddCommGroup N] [Module A N] [Module.Finite A N],
      (∀ a ∈ I ^ n, ∀ x : N, a • x = 0) → TorOneVanishing A M N := by
  intro n
  induction n with
  | zero =>
    intro N _ _ _ hN
    have : Subsingleton N := ⟨fun x y => by
      rw [← one_smul A x, ← one_smul A y, hN 1 (by simp) x, hN 1 (by simp) y]⟩
    exact torOneVanishing_of_subsingleton
  | succ n ih =>
    intro N _ _ _ hN
    let N' : Submodule A N := I ^ n • ⊤
    have hN'k : ∀ a ∈ I, ∀ x : N', a • x = 0 := by
      rintro a ha ⟨x, hx⟩
      apply Subtype.ext
      show a • x = 0
      refine Submodule.smul_induction_on (p := fun x => a • x = (0 : N)) hx
        (fun b hb y _ => ?_) (fun y z hy hz => ?_)
      · rw [smul_smul]
        exact hN _ (by rw [pow_succ, mul_comm a b]; exact Ideal.mul_mem_mul hb ha) y
      · rw [smul_add, hy, hz, add_zero]
    have : IsNoetherian A N := isNoetherian_of_isNoetherianRing_of_finite A N
    obtain ⟨k, s, hs⟩ := Module.Finite.exists_fin (R := A) (M := N')
    have h1 : TorOneVanishing A M N' := torOneVanishing_of_finite_of_smul_eq_zero hT k N' hN'k s hs
    have h2 : TorOneVanishing A M (N ⧸ N') := by
      refine ih (N ⧸ N') (fun a ha x => ?_)
      induction x using Submodule.Quotient.induction_on with
      | H x =>
        rw [← Submodule.Quotient.mk_smul,
          (Submodule.Quotient.mk_eq_zero N').mpr (Submodule.smul_mem_smul ha Submodule.mem_top)]
    exact torOneVanishing_of_exact N'.subtype N'.mkQ N'.injective_subtype (Submodule.mkQ_surjective _)
      (LinearMap.exact_subtype_mkQ N') h1 h2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.LocalFlatnessCriterion
