import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LocalChartDatum
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartDatumCover

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem away_le_of_inv_mem {A R'' : Subalgebra k K} {f : K} (hA : A ≤ R'') (hf : f⁻¹ ∈ R'') : away A f ≤ R'' :=
  Algebra.adjoin_le (Set.union_subset hA (by intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact hf))

theorem inv_smul_self {R : Subalgebra k K} {b : K} (hb0 : b ≠ 0) (hbi : b⁻¹ ∈ R) :
    (⟨b⁻¹, hbi⟩ : R) • b = 1 := by
  show b⁻¹ * b = 1
  exact inv_mul_cancel₀ hb0

theorem exists_mem_nonUnitsIn_isUnitIn_of_not_le (hb : ChartAxioms k) {A R O : Subalgebra k K} (hR : R ∈ spec A) (hAO : A ≤ O)
    (hno : ¬ R ≤ O) : ∃ b ∈ A, b ∈ nonUnitsIn O ∧ IsUnitIn R b := by
  by_contra hcon
  push_neg at hcon
  apply hno
  intro x hx
  obtain ⟨a, ha, d, hd, hdU, rfl⟩ := (hb.spec_iff.1 hR).2.2 x hx
  have hdO : IsUnitIn O d := by
    by_contra hn
    exact hcon d hd ⟨hAO hd, hn⟩ hdU
  rw [div_eq_mul_inv]
  exact mul_mem (hAO ha) hdO.2.2

theorem exists_isUnitIn_forall_not_le_of_finite (hb : ChartAxioms k) {A R : Subalgebra k K} (hR : R ∈ spec A) {Ds : Set (Subalgebra k K)}
    (hDf : Ds.Finite) (hno : ∀ O ∈ Ds, ¬ R ≤ O) :
    ∃ f ∈ A, IsUnitIn R f ∧ ∀ R'' ∈ spec A, IsUnitIn R'' f → ∀ O ∈ Ds, ¬ R'' ≤ O := by
  have hch : ∀ O : Subalgebra k K, ∃ b : K, O ∈ Ds → b ∈ A ∧ IsUnitIn R b ∧ (A ≤ O → b ∈ nonUnitsIn O) := by
    intro O
    by_cases hO : O ∈ Ds
    · by_cases hAO : A ≤ O
      · obtain ⟨b, hbA, hbN, hbU⟩ := exists_mem_nonUnitsIn_isUnitIn_of_not_le hb hR hAO (hno O hO)
        exact ⟨b, fun _ => ⟨hbA, hbU, fun _ => hbN⟩⟩
      · exact ⟨1, fun _ => ⟨one_mem _, ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩,
          fun h => absurd h hAO⟩⟩
    · exact ⟨1, fun h => absurd h hO⟩
  choose bOf hbOf using hch
  obtain ⟨f, hfA, hfU, hsub⟩ := hb.spread hR (hDf.image (fun O => (bOf O)⁻¹)) (by
    rintro _ ⟨O, hO, rfl⟩; exact (hbOf O hO).2.1.2.2)
  refine ⟨f, hfA, hfU, fun R'' hR'' hfR'' O hO hle => ?_⟩
  have hAR'' : A ≤ R'' := NormalizedBlowupProperties.le_of_mem_spec hR''
  by_cases hAO : A ≤ O
  · have hbN := (hbOf O hO).2.2 hAO
    have hinv : (bOf O)⁻¹ ∈ away A f := hsub ⟨O, hO, rfl⟩
    have hinvR : (bOf O)⁻¹ ∈ R'' := away_le_of_inv_mem hAR'' hfR''.2.2 hinv
    exact hbN.2 ⟨hbN.1, (hbOf O hO).2.1.2.1, hle hinvR⟩
  · exact hAO (hAR''.trans hle)

theorem spanIn_subset {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) : spanIn R T ⊆ R := fun x hx => by
  have := NormalizedBlowupProperties.mul_mem_of_mem_spanIn (le_refl R) (c := 1) (fun y hy => by rw [mul_one]; exact hT hy) hx
  rwa [mul_one] at this

theorem exists_isUnitIn_spanIn_singleton_of_eq (hb : ChartAxioms k) {A R : Subalgebra k K} (hR : R ∈ spec A) {I : IdealSheaf k K} {T : Set K}
    (hT : T.Finite) (hTA : T ⊆ A) (hIT : ∀ R'' ∈ spec A, I R'' = spanIn R'' T) {t : K}
    (ht : I R = spanIn R {t}) :
    ∃ f ∈ A, IsUnitIn R f ∧ ∃ a ∈ A, ∀ R'' ∈ spec A, IsUnitIn R'' f → I R'' = spanIn R'' {a} := by
  have hl := (hb.spec_iff.1 hR).2
  have hAR : A ≤ R := hl.1
  have htT : t ∈ spanIn R T := by
    rw [← hIT R hR, ht]; exact NormalizedBlowupProperties.subset_spanIn R {t} (Set.mem_singleton _)
  have htR : t ∈ R := spanIn_subset (fun x hx => hAR (hTA hx)) htT
  obtain ⟨a, ha, d, hd, hdU, hta⟩ := hl.2 t htR
  have hτ : ∀ τ ∈ T, τ ∈ spanIn R {a} := by
    intro τ hτT
    have : τ ∈ spanIn R {t} := by rw [← ht, hIT R hR]; exact NormalizedBlowupProperties.subset_spanIn R T hτT
    obtain ⟨r, hr⟩ := mem_span_singleton.1 this
    refine mem_span_singleton.2 ⟨r * ⟨d⁻¹, hdU.2.2⟩, ?_⟩
    rw [← hr, hta]
    show (r : K) * d⁻¹ * a = r * (a / d)
    rw [div_eq_mul_inv]; ring
  have haT : a ∈ spanIn R T := by
    have e : a = d * t := by rw [hta]; field_simp [hdU.2.1]
    rw [e]
    exact (span R T).smul_mem (⟨d, hAR hd⟩ : R) htT
  have hch : ∀ τ : K, ∃ b : K, τ ∈ T → b ∈ A ∧ IsUnitIn R b ∧ b * τ ∈ spanIn A {a} := by
    intro τ
    by_cases hτT : τ ∈ T
    · obtain ⟨b, hbA, hbU, hbm⟩ := (hb.span_loc hl).1 (hτ τ hτT)
      exact ⟨b, fun _ => ⟨hbA, hbU, hbm⟩⟩
    · exact ⟨1, fun h => absurd h hτT⟩
  choose bOf hbOf using hch
  obtain ⟨b0, hb0A, hb0U, hb0m⟩ := (hb.span_loc hl).1 haT
  obtain ⟨f, hfA, hfU, hsub⟩ := hb.spread hR ((hT.image (fun τ => (bOf τ)⁻¹)).union (Set.finite_singleton b0⁻¹))
    (by
      rintro _ (⟨τ, hτT, rfl⟩ | hx)
      · exact (hbOf τ hτT).2.1.2.2
      · rw [Set.mem_singleton_iff.1 hx]; exact hb0U.2.2)
  refine ⟨f, hfA, hfU, a, ha, fun R'' hR'' hfR'' => ?_⟩
  have hAR'' : A ≤ R'' := NormalizedBlowupProperties.le_of_mem_spec hR''
  have hfl : away A f ≤ R'' := away_le_of_inv_mem hAR'' hfR''.2.2
  rw [hIT R'' hR'']
  apply Set.Subset.antisymm
  · have : span R'' T ≤ span R'' {a} := by
      rw [span_le]
      intro τ hτT
      have hbτ := hbOf τ hτT
      have hinv : (bOf τ)⁻¹ ∈ R'' := hfl (hsub (Or.inl ⟨τ, hτT, rfl⟩))
      have hm : bOf τ * τ ∈ spanIn R'' {a} := NormalizedBlowupProperties.spanIn_mono hAR'' hbτ.2.2
      have := (span R'' {a}).smul_mem (⟨(bOf τ)⁻¹, hinv⟩ : R'') hm
      have e : (⟨(bOf τ)⁻¹, hinv⟩ : R'') • (bOf τ * τ) = τ := by
        show (bOf τ)⁻¹ * (bOf τ * τ) = τ
        rw [← mul_assoc, inv_mul_cancel₀ hbτ.2.1.2.1, one_mul]
      rwa [e] at this
    exact this
  · have : span R'' {a} ≤ span R'' T := by
      rw [span_le, Set.singleton_subset_iff]
      have hinv : b0⁻¹ ∈ R'' := hfl (hsub (Or.inr (Set.mem_singleton _)))
      have hm : b0 * a ∈ spanIn R'' T := NormalizedBlowupProperties.spanIn_mono hAR'' hb0m
      have := (span R'' T).smul_mem (⟨b0⁻¹, hinv⟩ : R'') hm
      have e : (⟨b0⁻¹, hinv⟩ : R'') • (b0 * a) = a := by
        show b0⁻¹ * (b0 * a) = a
        rw [← mul_assoc, inv_mul_cancel₀ hb0U.2.1, one_mul]
      rwa [e] at this
    exact this

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartDatumCover
