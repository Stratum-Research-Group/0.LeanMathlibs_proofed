import Desingularization.SemistableReduction.EquivariantFamilies.GaussTupleExtension
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ShiftAction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]

theorem isPointOverValuation_restrict_iff_norm_eq {M : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {P : M →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} :
    IsPointOverValuation (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) M) P ↔ ∀ f, ‖P f‖ = ‖(f : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ := by
  constructor
  · intro h f
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) (h f)
    simpa [Desingularization.restrict, normValuation_apply] using this
  · intro h f
    ext
    simpa [Desingularization.restrict, normValuation_apply] using h f

theorem isOverValuation_iff_norm_eq {M : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {P : M →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} :
    IsOverValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P ↔ ∀ f, ‖P f‖ = ‖(f : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ := by
  constructor
  · intro h f
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) (h f)
    simpa [normValuation_apply] using this
  · intro h f
    ext
    simpa [normValuation_apply] using h f

section
variable {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (C : MonomialChart (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K)

theorem norm_le_one_of_mem_localRing {f : Desingularization.AbsorbingWords.RealHahnSeries κ} (hf : f ∈ C.R) : ‖f‖ ≤ 1 := by
  obtain ⟨B, hB, hR⟩ := C.aff
  have hf' : f ∈ localizationSetAtCenter (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) B := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf'
  have hg1 := hB.2.1 g hg
  rw [normValuation_apply] at h1 hg1
  have h1' : ‖h‖ = 1 := by simpa using congrArg (fun x : ℝ≥0 => (x : ℝ)) h1
  rw [norm_div, h1', div_one]
  exact_mod_cast hg1

theorem mem_localRing_of_mem_of_eq_centerSubalgebra {B : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (hR : (C.R : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) = localizationSetAtCenter (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) B)
    {g : Desingularization.AbsorbingWords.RealHahnSeries κ} (hg : g ∈ B) : g ∈ C.R := by
  have : g ∈ localizationSetAtCenter (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) B := ⟨g, hg, 1, one_mem _, by simp, by simp⟩
  rw [← hR] at this
  exact this

theorem localRing_le_toSubalgebra : C.R ≤ K.toSubalgebra := by
  intro f hf
  obtain ⟨B, hB, hR⟩ := C.aff
  have hf' : f ∈ localizationSetAtCenter (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) B := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf'
  have hgK : g ∈ K := (hB.2.2 g).2 ⟨g, hg, 1, one_mem _, by simp⟩
  have hhK : h ∈ K := (hB.2.2 h).2 ⟨h, hh, 1, one_mem _, by simp⟩
  show g / h ∈ K
  exact div_mem hgK hhK

theorem coordinates_mem_localRing (i : C.CoordinateIndex) : C.coordinates i ∈ C.R := by
  rcases i with i | i | i
  · exact (C.x_mem i).1
  · exact (C.y_mem i).1
  · exact C.W_mem i

theorem algHom_ext_of_eq_on_localRing {F : Type u} [Field F] [Algebra k F] {Q₁ Q₂ : K →ₐ[k] F}
    (h : ∀ f : K, (f : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ C.R → Q₁ f = Q₂ f) : Q₁ = Q₂ := by
  obtain ⟨B, hB, hR⟩ := C.aff
  ext f
  obtain ⟨g, hg, h', hh, hf⟩ := (hB.2.2 f).1 f.2
  have hgK : g ∈ K := (hB.2.2 g).2 ⟨g, hg, 1, one_mem _, by simp⟩
  have hhK : h' ∈ K := (hB.2.2 h').2 ⟨h', hh, 1, one_mem _, by simp⟩
  have e : f = (⟨g, hgK⟩ : K) / ⟨h', hhK⟩ := Subtype.ext (by rw [IntermediateField.coe_div]; exact hf)
  rw [e, map_div₀, map_div₀, h _ (mem_localRing_of_mem_of_eq_centerSubalgebra C hR hg), h _ (mem_localRing_of_mem_of_eq_centerSubalgebra C hR hh)]

variable [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)]

theorem eq_of_isTranslate (hPS : Charts.ExistsUniquePointOfCoordinates k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ))) (j : Fin C.c)
    {P Q₁ Q₂ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {b : Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : IsOverValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P) (hb : ‖b‖ < 1)
    (h1 : IsTranslate C j P b Q₁) (h2 : IsTranslate C j P b Q₂) : Q₁ = Q₂ := by
  have hRK := localRing_le_toSubalgebra C
  let ι : C.R →ₐ[k] K :=
    { toFun := (fun f => ⟨f, hRK f.2⟩), map_one' := rfl, map_mul' := (fun _ _ => rfl),
      map_zero' := rfl, map_add' := (fun _ _ => rfl), commutes' := (fun _ => rfl) }
  have hP' := isOverValuation_iff_norm_eq.1 hP
  have hcen : Charts.IsCentred (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) C (P.comp ι) := fun f => by
    refine ⟨?_, fun hf => ?_⟩
    · rw [normValuation_apply, ← NNReal.coe_le_coe]
      simpa [ι, hP'] using norm_le_one_of_mem_localRing C f.2
    · rw [normValuation_apply, ← NNReal.coe_lt_coe]
      rw [normValuation_apply, ← NNReal.coe_lt_coe] at hf
      simpa [ι, hP'] using hf
  let T : C.CoordinateIndex → Desingularization.AbsorbingWords.RealHahnSeries κ := fun i =>
    P ⟨C.coordinates i, hRK (coordinates_mem_localRing C i)⟩ + if i = Sum.inr (Sum.inl j) then b else 0
  have hT : ∀ i (f : C.R), (f : Desingularization.AbsorbingWords.RealHahnSeries κ) = C.coordinates i → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (T i - P.comp ι f) < 1 := by
    intro i f hf
    have : (⟨C.coordinates i, hRK (coordinates_mem_localRing C i)⟩ : K) = ι f := Subtype.ext hf.symm
    simp only [T, this, AlgHom.comp_apply, add_sub_cancel_left, normValuation_apply]
    split_ifs
    · exact_mod_cast hb
    · simp
  obtain ⟨Q, -, hQ⟩ := hPS K C (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (P.comp ι) hcen T hT
  have key : ∀ Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, IsTranslate C j P b Q' → Q'.comp ι = Q := fun Q' hQ' => by
    refine hQ _ ⟨fun i f hf => ?_, fun f => ?_⟩
    · have : ι f = (⟨C.coordinates i, hRK (coordinates_mem_localRing C i)⟩ : K) := Subtype.ext hf
      simp only [AlgHom.comp_apply, this, T]
      exact hQ'.2 i _ rfl
    · rw [normValuation_apply, ← NNReal.coe_lt_coe]
      simpa using hQ'.1 (ι f) f.2
  refine algHom_ext_of_eq_on_localRing C fun f hf => ?_
  have e1 := congrArg (fun φ : C.R →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ => φ ⟨f, hf⟩) ((key Q₁ h1).trans (key Q₂ h2).symm)
  exact e1

end

section
variable {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (C : MonomialChart (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (j : Fin C.c)
  (r : ℝ≥0) (u : Desingularization.AbsorbingWords.RealHahnSeries κ)

theorem le_sup_adjoin : K ≤ K ⊔ k⟮u⟯ := le_sup_left

theorem mem_sup_adjoin : u ∈ K ⊔ k⟮u⟯ :=
  (le_sup_right : k⟮u⟯ ≤ K ⊔ k⟮u⟯) (mem_adjoin_simple_self k u)

theorem singleton_tuple_mem_sup_adjoin (i : Fin 1) : (![u] : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ) i ∈ K ⊔ k⟮u⟯ := by
  rw [Subsingleton.elim i 0]; exact mem_sup_adjoin u

theorem sup_adjoin_le_sup_adjoin_range_singleton : K ⊔ k⟮u⟯ ≤ K ⊔ adjoin k (range (![u] : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ)) :=
  sup_le le_sup_left (le_sup_right.trans' (adjoin_le_iff.2 fun x hx => by
    rw [mem_singleton_iff.1 hx]; exact subset_adjoin k _ ⟨0, rfl⟩))

structure ShiftHypotheses : Prop where
  good : ClosedDiscShiftsSameGraded C j r
  gauss : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K.val ![u] (fun _ => r)
  r0 : 0 < r
  r1 : r < 1
  pt : Charts.ExistsUniquePointOfCoordinates k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ))

variable {u} in
def IsShiftFixingGenerator (P ψ : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s : Desingularization.AbsorbingWords.RealHahnSeries κ) :
    Prop :=
  IsTranslate C j (P.comp (IntermediateField.inclusion (le_sup_adjoin u))) (P ⟨u, mem_sup_adjoin u⟩ * s)
    (ψ.comp (IntermediateField.inclusion (le_sup_adjoin u))) ∧ ψ ⟨u, mem_sup_adjoin u⟩ = P ⟨u, mem_sup_adjoin u⟩

theorem exists_isShiftFixingGenerator_sameGraded {P : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {s : Desingularization.AbsorbingWords.RealHahnSeries κ}
    (h : ShiftHypotheses C j r u ∧ IsPointOverValuation (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K ⊔ k⟮u⟯)) P ∧ ‖s‖ ≤ 1) :
    ∃ ψ, IsShiftFixingGenerator C j P ψ s ∧ Desingularization.AbsorbingWords.SameGraded P ψ := by
  obtain ⟨H, hP, hs⟩ := h
  have hPi := isPointOverValuation_restrict_iff_norm_eq.1 hP
  have hOv : IsOverValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (P.comp (IntermediateField.inclusion (le_sup_adjoin u))) :=
    isOverValuation_iff_norm_eq.2 fun f => hPi _
  have hu : ‖u‖ = r := (norm_eq_and_norm_coeff_le_of_isGaussTuple H.gauss).1 0
  have hb : ‖P ⟨u, mem_sup_adjoin u⟩ * s‖₊ ≤ r := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, norm_mul, hPi]
    change ‖u‖ * ‖s‖ ≤ r
    rw [hu]
    exact mul_le_of_le_one_right r.2 hs
  obtain ⟨Q, hsh, hsg⟩ := H.good _ _ hOv hb
  have hG1 := isGaussTuple_comp_isometry (le_sup_adjoin u) (singleton_tuple_mem_sup_adjoin u) H.gauss P hPi
  have hG2 := isGaussTuple_of_sameGraded hsg hG1
  have hQ : ∀ x, ‖Q x‖ = ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ := fun x => by
    rw [hsg.norm_eq, AlgHom.comp_apply, hPi]; rfl
  obtain ⟨ψ, hψ1, hψ2, hψ3⟩ :=
    exists_isometric_extension_of_isGaussTuple (le_sup_adjoin u) (singleton_tuple_mem_sup_adjoin u) (sup_adjoin_le_sup_adjoin_range_singleton u) (fun _ => H.r0) H.gauss hQ hG2
  have hc : ψ.comp (IntermediateField.inclusion (le_sup_adjoin u)) = Q := AlgHom.ext hψ1
  refine ⟨ψ, ⟨?_, hψ2 0⟩, ?_⟩
  · rw [hc]; exact hsh
  · refine sameGraded_of_isGaussTuple_of_eq_on_tuple (le_sup_adjoin u) (singleton_tuple_mem_sup_adjoin u) (sup_adjoin_le_sup_adjoin_range_singleton u) H.gauss hPi ?_ fun i => (hψ2 i).symm
    rw [hc]; exact hsg

variable {C j r u}

open Classical in
noncomputable def shiftAction (P : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (s : Desingularization.AbsorbingWords.RealHahnSeries κ) : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ :=
  if h : ShiftHypotheses C j r u ∧ IsPointOverValuation (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K ⊔ k⟮u⟯)) P ∧ ‖s‖ ≤ 1 then
    Classical.choose (exists_isShiftFixingGenerator_sameGraded C j r u h) else P

section
variable {P : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {s : Desingularization.AbsorbingWords.RealHahnSeries κ}

theorem isShiftFixingGenerator_shiftAction_and_sameGraded (H : ShiftHypotheses C j r u) (hP : IsPointOverValuation (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K ⊔ k⟮u⟯)) P)
    (hs : ‖s‖ ≤ 1) : IsShiftFixingGenerator C j P (shiftAction (C := C) (j := j) (r := r) P s) s ∧
      Desingularization.AbsorbingWords.SameGraded P (shiftAction (C := C) (j := j) (r := r) P s) := by
  have h : ShiftHypotheses C j r u ∧ IsPointOverValuation (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K ⊔ k⟮u⟯)) P ∧ ‖s‖ ≤ 1 := ⟨H, hP, hs⟩
  unfold shiftAction
  rw [dif_pos h]
  exact Classical.choose_spec (exists_isShiftFixingGenerator_sameGraded C j r u h)

variable [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)]

theorem eq_shiftAction_of_isShiftFixingGenerator (H : ShiftHypotheses C j r u) (hP : IsPointOverValuation (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K ⊔ k⟮u⟯)) P)
    (hs : ‖s‖ ≤ 1) {ψ : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hψ : IsShiftFixingGenerator C j P ψ s) : ψ = shiftAction (C := C) (j := j) (r := r) P s := by
  have hPi := isPointOverValuation_restrict_iff_norm_eq.1 hP
  have h2 := (isShiftFixingGenerator_shiftAction_and_sameGraded H hP hs).1
  have hu : ‖u‖ = r := (norm_eq_and_norm_coeff_le_of_isGaussTuple H.gauss).1 0
  have hb : ‖P ⟨u, mem_sup_adjoin u⟩ * s‖ < 1 := by
    rw [norm_mul, hPi]
    change ‖u‖ * ‖s‖ < 1
    rw [hu]
    exact (mul_le_of_le_one_right r.2 hs).trans_lt (by exact_mod_cast H.r1)
  have hQ := eq_of_isTranslate C H.pt j (isOverValuation_iff_norm_eq.2 fun f => hPi _) hb hψ.1 h2.1
  refine algHom_ext_of_eq_on_tuple (le_sup_adjoin u) (singleton_tuple_mem_sup_adjoin u) (sup_adjoin_le_sup_adjoin_range_singleton u) (fun x => ?_) (fun i => ?_)
  · exact congrArg (fun φ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ => φ x) hQ
  · rw [Subsingleton.elim i 0]
    exact hψ.2.trans h2.2.symm

end
end
end Desingularization.SemistableReduction.EquivariantActions.ShiftAction
