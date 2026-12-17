import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoactionProperties
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.PatchDenominators
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace OpenCovers

variable {k : Type u} [Field k]

theorem exists_away_extension {F : Type u} [Field F] [Algebra k F] (A : Subalgebra k F) {f : F} (hf : f ∈ A)
    {Λ : Type u} [CommRing Λ] [Algebra k Λ] [Nontrivial Λ] (ψ : A →ₐ[k] Λ) (hu : IsUnit (ψ ⟨f, hf⟩)) :
    ∃ ψ' : Desingularization.SemistableReduction.BirationalAlgebra.away A f →ₐ[k] Λ, ∀ x (hx : x ∈ A),
      ψ' ⟨x, Algebra.subset_adjoin (Or.inl hx)⟩ = ψ ⟨x, hx⟩ := by
  classical
  have hf0 : f ≠ 0 := by
    rintro rfl
    have h0 : ψ ⟨0, hf⟩ = 0 := by
      have : (⟨0, hf⟩ : A) = 0 := rfl
      rw [this, map_zero]
    rw [h0] at hu
    exact not_isUnit_zero hu
  have hle : A ≤ Desingularization.SemistableReduction.BirationalAlgebra.away A f :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  let _ : Algebra A (Desingularization.SemistableReduction.BirationalAlgebra.away A f) :=
    (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have hinv : f⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A f :=
    Algebra.subset_adjoin (Or.inr rfl)
  have hpow : ∀ x ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A f,
      ∃ n : ℕ, f ^ n * x ∈ A := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hf0]; exact A.one_mem⟩
    | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact A.algebraMap_mem r⟩
    | add x y _ _ hx hy =>
      obtain ⟨n, hn⟩ := hx
      obtain ⟨m, hm⟩ := hy
      refine ⟨n + m, ?_⟩
      have e : f ^ (n + m) * (x + y) = f ^ m * (f ^ n * x) + f ^ n * (f ^ m * y) := by ring
      rw [e]
      exact A.add_mem (A.mul_mem (A.pow_mem hf m) hn) (A.mul_mem (A.pow_mem hf n) hm)
    | mul x y _ _ hx hy =>
      obtain ⟨n, hn⟩ := hx
      obtain ⟨m, hm⟩ := hy
      refine ⟨n + m, ?_⟩
      have e : f ^ (n + m) * (x * y) = (f ^ n * x) * (f ^ m * y) := by ring
      rw [e]
      exact A.mul_mem hn hm
  have hloc : IsLocalization.Away (⟨f, hf⟩ : A) (Desingularization.SemistableReduction.BirationalAlgebra.away A f) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      rw [map_pow]
      apply IsUnit.pow
      refine isUnit_iff_exists_inv.mpr ⟨⟨f⁻¹, hinv⟩, ?_⟩
      apply Subtype.ext
      show f * f⁻¹ = 1
      exact mul_inv_cancel₀ hf0
    · rintro ⟨x, hx⟩
      obtain ⟨n, hn⟩ := hpow x hx
      refine ⟨⟨⟨f ^ n * x, hn⟩, ⟨⟨f, hf⟩ ^ n, n, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      show x * f ^ n = f ^ n * x
      ring
    · intro a b hab
      refine ⟨1, ?_⟩
      have e : a = b := Subtype.ext
        (congrArg (fun z : Desingularization.SemistableReduction.BirationalAlgebra.away A f => (z : F)) hab)
      rw [e]
  let φ := IsLocalization.Away.lift (⟨f, hf⟩ : A)
    (S := Desingularization.SemistableReduction.BirationalAlgebra.away A f) (g := (ψ : A →+* Λ)) hu
  have hφ : ∀ a : A, φ (algebraMap A _ a) = ψ a := fun a =>
    IsLocalization.lift_eq _ a
  refine ⟨{ φ with commutes' := fun r => ?_ }, fun x hx => hφ ⟨x, hx⟩⟩
  have e : algebraMap k (Desingularization.SemistableReduction.BirationalAlgebra.away A f) r =
      algebraMap A _ (algebraMap k A r) := rfl
  show φ (algebraMap k _ r) = algebraMap k Λ r
  rw [e, hφ, AlgHom.commutes]

theorem exists_sum_mul_eq_one {R : Type u} [CommRing R] [Algebra k R] {ι : Type*} [Fintype ι] (f : ι → R)
    (h : ∀ (κ : Type u) [Field κ] [Algebra k κ] (ψ : R →ₐ[k] κ), ∃ i, ψ (f i) ≠ 0) :
    ∃ c : ι → R, ∑ i, c i * f i = 1 := by
  classical
  have hspan : Ideal.span (Set.range f) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hsm⟩ := Ideal.exists_le_maximal _ hne
    let _ := Ideal.Quotient.field m
    obtain ⟨i, hi⟩ := h (R ⧸ m) (Ideal.Quotient.mkₐ k m)
    apply hi
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hsm (Ideal.subset_span ⟨i, rfl⟩)
  have h1 : (1 : R) ∈ Ideal.span (Set.range f) := by
    rw [hspan]
    exact Submodule.mem_top
  exact Ideal.mem_span_range_iff_exists_fun.mp h1

theorem exists_unit_of_map_top {R Λ : Type u} [CommRing R] [CommRing Λ] [IsLocalRing Λ] (g : R →+* Λ)
    {𝔟 : Ideal R} {B : Set R} (hle : 𝔟 ≤ (Ideal.span B).radical) (htop : Ideal.map g 𝔟 = ⊤) :
    ∃ b ∈ B, IsUnit (g b) := by
  by_contra hno
  push Not at hno
  have hB : Ideal.span B ≤ (IsLocalRing.maximalIdeal Λ).comap g := by
    rw [Ideal.span_le]
    intro b hb
    exact (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr (hno b hb))
  have h2 : 𝔟 ≤ (IsLocalRing.maximalIdeal Λ).comap g :=
    hle.trans ((Ideal.IsPrime.radical_le_iff (Ideal.comap_isPrime g _)).mpr hB)
  have h3 : Ideal.map g 𝔟 ≤ IsLocalRing.maximalIdeal Λ := Ideal.map_le_iff_le_comap.mpr h2
  rw [htop] at h3
  exact (IsLocalRing.maximalIdeal.isMaximal Λ).ne_top (top_le_iff.mp h3)

theorem exists_eval_ne_zero_of_le_radical {L : ℕ} {κ : Type u} [Field κ] [Algebra k κ] {IB aB : Ideal (MvPolynomial (Fin L) k)}
    {Hs : Finset (MvPolynomial (Fin L) k)} (hle : aB ≤ (Ideal.span (Hs : Set (MvPolynomial (Fin L) k)) ⊔ IB).radical)
    {c : Fin L → κ} (hc : PointOfIdeals IB aB c) : ∃ h ∈ Hs, MvPolynomial.aeval c h ≠ 0 := by
  classical
  by_contra hno
  push Not at hno
  have hP : (RingHom.ker (MvPolynomial.aeval (R := k) c).toRingHom).IsPrime := RingHom.ker_isPrime _
  have h1 : Ideal.span (Hs : Set (MvPolynomial (Fin L) k)) ⊔ IB ≤
      RingHom.ker (MvPolynomial.aeval (R := k) c).toRingHom := by
    refine sup_le ?_ ?_
    · rw [Ideal.span_le]
      intro p hp
      exact RingHom.mem_ker.mpr (hno p hp)
    · intro a ha
      exact RingHom.mem_ker.mpr (hc.1 a ha)
  have h2 : aB ≤ RingHom.ker (MvPolynomial.aeval (R := k) c).toRingHom :=
    hle.trans ((Ideal.IsPrime.radical_le_iff hP).mpr h1)
  have h3 : Ideal.map (MvPolynomial.aeval (R := k) c).toRingHom aB ≤ ⊥ := by
    rw [Ideal.map_le_iff_le_comap, ← RingHom.ker_eq_comap_bot]
    exact h2
  rw [hc.2] at h3
  exact (bot_ne_top (α := Ideal κ)) (le_bot_iff.mp h3).symm

theorem representation_map {r L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k)) {D E : Type u} [CommRing D]
    [Algebra k D] [CommRing E] [Algebra k E] (f : D →ₐ[k] E) (g₀ : GL (Fin r) D) (u v : Dˣ) :
    (representationEval ρ g₀ u v).map f = representationEval ρ (Matrix.GeneralLinearGroup.map (f : D →+* E) g₀) (Units.map (f : D →* E) u)
      (Units.map (f : D →* E) v) := by
  unfold representationEval
  rw [Matrix.map_map]
  congr 1
  funext p
  rw [Function.comp_apply, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext i
  rcases i with ij | ij | i
  · simp
  · simp only [Sum.elim_inr, Sum.elim_inl]
    rw [← map_inv, Matrix.GeneralLinearGroup.map_apply]
    rfl
  · simp only [Sum.elim_inr]
    split_ifs <;> simp

end OpenCovers

end

end Desingularization.FunctorialResolution.JetTubes
