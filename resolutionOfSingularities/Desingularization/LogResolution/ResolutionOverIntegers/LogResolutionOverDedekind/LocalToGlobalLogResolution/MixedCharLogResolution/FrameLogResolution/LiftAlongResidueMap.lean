import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.AdmissibleIdealPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdmissibleIdealPullback

section
open Classical
variable {Λ K KH : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field KH] [Algebra Λ KH]
  {O : Subalgebra Λ K} (ρ : O →ₐ[Λ] KH)

noncomputable def liftAlongResidueMap (w' : LocalSeminorm Λ KH) (R0 : Subalgebra Λ K) (hR0O : R0 ≤ O)
    (hloc : ∀ x : O, (x : K) ∈ R0 → ρ x ∈ w'.R ∧ (IsUnitIn w'.R (ρ x) → IsUnitIn R0 (x : K))) : LocalSeminorm Λ K where
  R := R0
  v := fun x => if h : x ∈ R0 then w'.v (ρ ⟨x, hR0O h⟩) else 0
  junk := fun x hx => by simp [hx]
  nonneg := fun x => by
    by_cases h : x ∈ R0
    · simp only [h, dif_pos]; exact w'.nonneg _
    · simp [h]
  one := by
    simp only [R0.one_mem, dif_pos]
    have : (⟨1, hR0O R0.one_mem⟩ : O) = 1 := rfl
    rw [this, map_one]; exact w'.one
  mul := fun x hx y hy => by
    simp only [hx, hy, R0.mul_mem hx hy, dif_pos]
    have : (⟨x * y, hR0O (R0.mul_mem hx hy)⟩ : O) = ⟨x, hR0O hx⟩ * ⟨y, hR0O hy⟩ := rfl
    rw [this, map_mul]
    exact w'.mul _ (hloc _ hx).1 _ (hloc _ hy).1
  add := fun x hx y hy => by
    simp only [hx, hy, R0.add_mem hx hy, dif_pos]
    have : (⟨x + y, hR0O (R0.add_mem hx hy)⟩ : O) = ⟨x, hR0O hx⟩ + ⟨y, hR0O hy⟩ := rfl
    rw [this, map_add]
    exact w'.add _ (hloc _ hx).1 _ (hloc _ hy).1
  triv := fun c => by
    have hc : algebraMap Λ K c ∈ R0 := R0.algebraMap_mem c
    simp only [hc, dif_pos]
    have : (⟨algebraMap Λ K c, hR0O hc⟩ : O) = algebraMap Λ O c := rfl
    rw [this, ρ.commutes]; exact w'.triv c
  supp := fun x hx => by
    simp only [hx, dif_pos]
    rw [w'.supp _ (hloc _ hx).1]
    constructor
    · intro h hU
      apply h
      obtain ⟨-, hx0, hxi⟩ := hU
      have hxiO : x⁻¹ ∈ O := hR0O hxi
      have hmul : ρ ⟨x, hR0O hx⟩ * ρ ⟨_, hxiO⟩ = 1 := by
        rw [← map_mul, ← map_one ρ]; congr 1; apply Subtype.ext; simp [hx0]
      refine ⟨(hloc _ hx).1, fun h0 => ?_, ?_⟩
      · rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
      · rw [inv_eq_of_mul_eq_one_right hmul]; exact (hloc ⟨_, hxiO⟩ hxi).1
    · intro h hU; exact h ((hloc _ hx).2 hU)

theorem liftAlongResidueMap_toFun {w' : LocalSeminorm Λ KH} {R0 : Subalgebra Λ K} {hR0O : R0 ≤ O} {hloc} (x : O) (hx : (x : K) ∈ R0) :
    (liftAlongResidueMap ρ w' R0 hR0O hloc).v x = w'.v (ρ x) := by
  show (if h : (x : K) ∈ R0 then w'.v (ρ ⟨x, hR0O h⟩) else 0) = _
  rw [dif_pos hx]

theorem liftAlongResidueMap_point {w' : LocalSeminorm Λ KH} {R0 : Subalgebra Λ K} {hR0O : R0 ≤ O} {hloc} :
    (liftAlongResidueMap ρ w' R0 hR0O hloc).R = R0 := rfl

theorem liftAlongResidueMap_isCentredAt {w' : LocalSeminorm Λ KH} {R0 : Subalgebra Λ K} {hR0O : R0 ≤ O} {hloc} {S : Subalgebra Λ KH}
    (hS : w'.IsCentredAt S) {RY : Subalgebra Λ K} (hRY : RY ≤ R0)
    (hm : ∀ y : O, (y : K) ∈ RY → ρ y ∈ S ∧ (IsUnitIn S (ρ y) → IsUnitIn RY (y : K))) :
    (liftAlongResidueMap ρ w' R0 hR0O hloc).IsCentredAt RY := by
  refine ⟨hRY, fun f hf => ?_⟩
  have hfO : f ∈ O := hR0O (hRY hf)
  have e := liftAlongResidueMap_toFun ρ (w' := w') (R0 := R0) (hR0O := hR0O) (hloc := hloc) ⟨f, hfO⟩ (hRY hf)
  rw [e]
  obtain ⟨h1, h2⟩ := hS.2 _ (hm ⟨f, hfO⟩ hf).1
  refine ⟨h1, ?_⟩
  rw [h2]
  constructor
  · intro hn hU
    apply hn
    obtain ⟨-, hf0, hfi⟩ := hU
    have hfiO : f⁻¹ ∈ O := hR0O (hRY hfi)
    have hmul : ρ ⟨f, hfO⟩ * ρ ⟨_, hfiO⟩ = 1 := by
      rw [← map_mul, ← map_one ρ]; congr 1; apply Subtype.ext; simp [hf0]
    refine ⟨(hm _ hf).1, fun h0 => ?_, ?_⟩
    · rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    · rw [inv_eq_of_mul_eq_one_right hmul]; exact (hm ⟨_, hfiO⟩ hfi).1
  · intro hn hU
    exact hn ((hm _ hf).2 hU)

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdmissibleIdealPullback
