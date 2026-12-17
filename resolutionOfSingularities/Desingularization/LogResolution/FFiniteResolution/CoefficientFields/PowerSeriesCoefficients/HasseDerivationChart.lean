import Desingularization.MathlibCompat.RingHom
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChartSteps
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationOfResidueLift
open scoped NNReal
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CompletionInclusion

variable {p : ℕ} [hp : Fact p.Prime]

theorem mem_adicCompletion_of_mem {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) {g : Ω} (hg : g ∈ R) :
    g ∈ adicCompletion w R := by
  refine ⟨fun _ => ⟨g, hg⟩, fun N => by simp, fun ε hε => ⟨0, fun N _ => by simpa using hε⟩⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CompletionInclusion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

variable (p : ℕ) [hp : Fact p.Prime]

set_option synthInstance.maxHeartbeats 400000 in
theorem firstHasseOperatorIsDerivation : FirstHasseOperatorIsDerivation.{u} p := by
  intro Ω _ _ w κ l S wc wlog DD hH hpres
  classical
  obtain ⟨h0, hLA, -, -, -, -, -⟩ := hH
  have hsub : ∀ g ∈ S.ambientSubring, g ∈ adicCompletion w S.ambientSubring := fun g hg => CompletionInclusion.mem_adicCompletion_of_mem w S.ambientSubring hg
  obtain ⟨-, -, hfr, -⟩ := S.regm
  have hmemA : ∀ g : S.S, ((g : l) : Ω) ∈ S.ambientSubring := fun g =>
    Subalgebra.mem_toSubring.2 (Subalgebra.mem_map.2 ⟨g, g.2, rfl⟩)
  have hmemR : ∀ z ∈ S.ambientSubring, ∃ g : S.S, ((g : l) : Ω) = z := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 (Subalgebra.mem_toSubring.1 hz)
    exact ⟨⟨y, hy⟩, rfl⟩
  choose! dR hdR using fun g : S.S => hmemR (DD 1 ((g : l) : Ω)) (hpres 1 _ (hmemA g))
  have hD0 : ∀ g : S.S, DD 0 ((g : l) : Ω) = ((g : l) : Ω) := fun g => h0 _ (hsub _ (hmemA g))
  have hadd : ∀ f g : S.S, DD 1 (((f + g : S.S) : l) : Ω) = DD 1 ((f : l) : Ω) + DD 1 ((g : l) : Ω) := by
    intro f g
    have := (hLA 1 _ (hsub _ (hmemA f)) _ (hsub _ (hmemA g))).1
    simpa using this
  have hmul : ∀ f g : S.S, DD 1 (((f * g : S.S) : l) : Ω) =
      ((f : l) : Ω) * DD 1 ((g : l) : Ω) + DD 1 ((f : l) : Ω) * ((g : l) : Ω) := by
    intro f g
    have := (hLA 1 _ (hsub _ (hmemA f)) _ (hsub _ (hmemA g))).2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self] at this
    push_cast
    rw [this, hD0 f, hD0 g]
  have hcoe : ∀ g : S.S, (((dR g : S.S) : l) : Ω) = DD 1 ((g : l) : Ω) := hdR
  let φ : S.S →+* TrivSqZeroExt l l :=
    { toFun := fun g => ((g : l), ((dR g : S.S) : l))
      map_one' := by
        refine TrivSqZeroExt.ext rfl ?_
        show ((dR 1 : S.S) : l) = 0
        apply Subtype.val_injective
        have h := hmul 1 1
        simp only [mul_one] at h
        rw [hcoe]
        show DD 1 (((1 : S.S) : l) : Ω) = 0
        have h2 : DD 1 (((1 : S.S) : l) : Ω) = DD 1 (((1 : S.S) : l) : Ω) + DD 1 (((1 : S.S) : l) : Ω) := by
          conv_lhs => rw [h]
          simp
        simpa using h2
      map_mul' := by
        intro f g
        refine TrivSqZeroExt.ext rfl ?_
        show ((dR (f * g) : S.S) : l) = (f : l) • ((dR g : S.S) : l) + MulOpposite.op (g : l) • ((dR f : S.S) : l)
        apply Subtype.val_injective
        simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        show (((dR (f * g) : S.S) : l) : Ω) = ((f : l) : Ω) * (((dR g : S.S) : l) : Ω) + (((dR f : S.S) : l) : Ω) * ((g : l) : Ω)
        rw [hcoe, hcoe, hcoe, hmul]
      map_zero' := by
        refine TrivSqZeroExt.ext rfl ?_
        show ((dR 0 : S.S) : l) = 0
        apply Subtype.val_injective
        rw [hcoe]
        show DD 1 (((0 : S.S) : l) : Ω) = 0
        have h := hadd 0 0
        simp only [add_zero] at h
        simpa using h
      map_add' := by
        intro f g
        refine TrivSqZeroExt.ext rfl ?_
        show ((dR (f + g) : S.S) : l) = ((dR f : S.S) : l) + ((dR g : S.S) : l)
        apply Subtype.val_injective
        show (((dR (f + g) : S.S) : l) : Ω) = (((dR f : S.S) : l) : Ω) + (((dR g : S.S) : l) : Ω)
        rw [hcoe, hcoe, hcoe, hadd] }
  have hunit : ∀ y : nonZeroDivisors S.S, IsUnit (φ y) := by
    intro y
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    show IsUnit ((y : S.S) : l)
    refine isUnit_iff_ne_zero.2 ?_
    have := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := l) y.2
    exact this
  let ψ : l →+* TrivSqZeroExt l l := IsLocalization.lift hunit
  have hfst : ∀ x : l, (ψ x).fst = x := by
    have : ((TrivSqZeroExt.fstHom ℤ l l).toRingHom.comp ψ) = RingHom.id l := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors S.S) (RingHom.ext fun g => ?_)
      show (ψ (algebraMap S.S l g)).fst = algebraMap S.S l g
      rw [show ψ (algebraMap S.S l g) = φ g from IsLocalization.lift_eq hunit g]
      rfl
    intro x
    exact congrArg (fun f => f x) this
  let Da : l →+ l :=
    { toFun := fun x => (ψ x).snd
      map_zero' := by
        show (ψ 0).snd = 0
        rw [ψ.map_zero]; rfl
      map_add' := fun x y => by
        show (ψ (x + y)).snd = (ψ x).snd + (ψ y).snd
        rw [ψ.map_add]; rfl }
  let Dl : l →ₗ[ℤ] l := Da.toIntLinearMap
  refine ⟨Derivation.mk' Dl (fun a b => ?_), ?_⟩
  · show (ψ (a * b)).snd = a • (ψ b).snd + b • (ψ a).snd
    rw [ψ.map_mul, TrivSqZeroExt.snd_mul, hfst, hfst, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    simp only [smul_eq_mul]
    ring
  · intro g hg
    obtain ⟨a, ha⟩ := hmemR _ hg
    have hga : g = algebraMap S.S l a := Subtype.val_injective ha.symm
    subst hga
    show (((ψ (algebraMap S.S l a)).snd : l) : Ω) = DD 1 _
    rw [show ψ (algebraMap S.S l a) = φ a from IsLocalization.lift_eq hunit a]
    exact hcoe a

theorem chartCoordsArePBasis : ChartCoordsArePBasis.{u} p := by
  intro Ω _ _ w κ l hκ hvff S
  classical
  obtain ⟨hreg, hess, hfr, hle, hmax, hspan, hdim⟩ := S.regm
  have : CharP κ p := κ.subtype.charP κ.subtype.injective p
  have : CharP l p := (algebraMap l Ω).charP (algebraMap l Ω).injective p
  have : CharP S.S p := (algebraMap S.S l).charP (fun a b h => Subtype.ext h) p
  have hF : IsFrobeniusFinite p S.S := FrobeniusFiniteEssFiniteType.frobenius_finite_of_essFiniteType (p := p) κ S.S hκ
  have hv : ∀ x : S.S, Desingularization.restrict w l (x : l) = w ((x : l) : Ω) := fun x => rfl
  have hres : IsPBasis p (residue S.S ∘ S.W) := by
    intro f
    obtain ⟨g, rfl⟩ := residue_surjective f
    obtain ⟨a, ha⟩ := S.resSpan g
    refine ⟨fun I => residue S.S (a I), ?_, ?_⟩
    · have hm : (g - ∑ I, (∏ k, S.W k ^ (I k : ℕ)) * a I ^ p : S.S) ∈ maximalIdeal S.S := by
        rw [hmax]; push_cast; exact ha
      rw [← residue_eq_zero_iff, (residue S.S).map_sub, sub_eq_zero] at hm
      rw [hm, (residue S.S).map_finsetSum]
      simp only [map_mul, map_prod, map_pow, pMonomial, Function.comp]
    · intro b hb
      choose β hβ using fun I => residue_surjective (R := S.S) (b I)
      funext I
      rw [← hβ I]
      rw [← sub_eq_zero, ← (residue S.S).map_sub, residue_eq_zero_iff, hmax]
      by_contra hne
      have h1 : Desingularization.restrict w l ((β I - a I : S.S) : l) = 1 := le_antisymm (hle _) (not_lt.1 hne)
      have h2 := S.resInd (fun J => β J - a J) ⟨I, h1⟩
      have hm : (∑ J, (∏ k, S.W k ^ (J k : ℕ)) * (β J - a J) ^ p : S.S) ∈ maximalIdeal S.S := by
        rw [← residue_eq_zero_iff, (residue S.S).map_finsetSum]
        simp only [map_mul, map_prod, map_pow, (residue S.S).map_sub, sub_pow_char, hβ]
        have hm0 : (g - ∑ I, (∏ k, S.W k ^ (I k : ℕ)) * a I ^ p : S.S) ∈ maximalIdeal S.S := by
          rw [hmax]; push_cast; exact ha
        rw [← residue_eq_zero_iff, (residue S.S).map_sub, sub_eq_zero, (residue S.S).map_finsetSum] at hm0
        simp only [map_mul, map_prod, map_pow] at hm0
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [← hm0]
        simp only [pMonomial, Function.comp] at hb
        rw [hb]; exact sub_self _
      rw [hmax] at hm
      push_cast at hm h2
      rw [h2] at hm
      exact lt_irrefl _ hm
  have hK2 := PBasisProperties.isPBasisRegularParamsAppendResidueLift p S.S hreg hF _ S.s (Fin.append S.x S.y) S.W hspan hdim hres
  let ι : S.S →+* Ω := (algebraMap l Ω).comp (algebraMap S.S l)
  have hιinj : Function.Injective ι := (algebraMap l Ω).injective.comp (fun a b h => Subtype.ext h)
  have hco : ∀ i, S.absoluteCoords p w i = ι (Fin.append (Fin.append S.x S.y) S.W i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simp [CoordinateChart.absoluteCoords, CoordinateChart.boundary, ι]
      · simp [CoordinateChart.absoluteCoords, ι]
    · simp [CoordinateChart.absoluteCoords, ι]
  have hmemR : ∀ z ∈ S.ambientSubring, ∃ g : S.S, ι g = z := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 (Subalgebra.mem_toSubring.1 hz)
    exact ⟨⟨y, hy⟩, rfl⟩
  have hmemA : ∀ g : S.S, ι g ∈ S.ambientSubring := fun g =>
    Subalgebra.mem_toSubring.2 (Subalgebra.mem_map.2 ⟨g, g.2, rfl⟩)
  have hsum : ∀ a : (Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s) → Fin p) → S.S,
      ι (∑ I, pMonomial p (Fin.append (Fin.append S.x S.y) S.W) I * a I ^ p) =
        ∑ I, pMonomial p (S.absoluteCoords p w) I * ι (a I) ^ p := by
    intro a
    simp only [ι.map_finsetSum, map_mul, map_pow, pMonomial, map_prod, hco]
  refine ⟨fun f hf => ?_, fun a ha h0 I => ?_⟩
  · obtain ⟨g, rfl⟩ := hmemR f hf
    obtain ⟨a, ha, -⟩ := hK2 g
    refine ⟨fun I => ι (a I), fun I => hmemA _, ?_⟩
    rw [← hsum, ← ha]
  · choose b hb using fun I => hmemR (a I) (ha I)
    have h0' : ∑ I, pMonomial p (Fin.append (Fin.append S.x S.y) S.W) I * b I ^ p = 0 := by
      apply hιinj
      rw [hsum, map_zero]
      simp only [hb]; exact h0
    obtain ⟨c, -, hc⟩ := hK2 0
    have e1 := hc b h0'.symm
    have e2 := hc (fun _ => 0) (by simp [zero_pow hp.out.ne_zero])
    have : b I = 0 := congrFun (e1.trans e2.symm) I
    rw [← hb I, this, map_zero]

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
