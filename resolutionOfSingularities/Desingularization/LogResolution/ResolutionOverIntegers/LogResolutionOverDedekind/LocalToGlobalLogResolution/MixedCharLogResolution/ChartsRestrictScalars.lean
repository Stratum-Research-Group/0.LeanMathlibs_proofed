import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.RestrictSubalgebra
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

namespace ChartRestrictScalars

theorem adjoin_subset_of_algebraMap_mem {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ]
    [Algebra Λ'' K] [IsScalarTower Λ'' Λ K] (R : Subalgebra Λ'' K) (h : ∀ c : Λ, algebraMap Λ K c ∈ R)
    (S : Set K) (hS : S ⊆ R) : ∀ x ∈ Algebra.adjoin Λ S, x ∈ R :=
  fun _ hx => Algebra.adjoin_le (S := subalgebraOfAlgebraMapMem R h) (fun _ hy => hS hy) hx

theorem adjoin_eq_restrictSubalgebra_adjoin {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ]
    [Algebra Λ'' K] [IsScalarTower Λ'' Λ K] (S : Set K)
    (h : ∀ c : Λ, algebraMap Λ K c ∈ Algebra.adjoin Λ'' S) :
    Algebra.adjoin Λ'' S = restrictSubalgebra (Algebra.adjoin Λ S) := by
  apply le_antisymm
  · exact Algebra.adjoin_le fun x hx => (Algebra.subset_adjoin hx : x ∈ Algebra.adjoin Λ S)
  · intro x hx
    exact adjoin_subset_of_algebraMap_mem _ h S Algebra.subset_adjoin x hx

theorem subalgebraAdjoin_restrictSubalgebra {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ]
    [Algebra Λ'' K] [IsScalarTower Λ'' Λ K] (R : Subalgebra Λ K) : subalgebraAdjoin (restrictSubalgebra (Λ'' := Λ'') R) = R :=
  Algebra.adjoin_eq R

theorem restrictSubalgebra_subalgebraAdjoin {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ]
    [Algebra Λ'' K] [IsScalarTower Λ'' Λ K] (H : IsFiniteLocalBaseChange Λ Λ'' K) (R : Subalgebra Λ'' K)
    (hR : ∀ x : K, IsIntegral R x → x ∈ R) : restrictSubalgebra (subalgebraAdjoin (Λ := Λ) R) = R := by
  unfold subalgebraAdjoin
  rw [← adjoin_eq_restrictSubalgebra_adjoin (R : Set K) (fun c => Algebra.subset_adjoin (algebraMap_mem_of_isIntegrallyClosedIn H R hR c)),
    Algebra.adjoin_eq]

theorem fg_restrictSubalgebra {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ]
    [Algebra Λ'' K] [IsScalarTower Λ'' Λ K] (H : IsFiniteLocalBaseChange Λ Λ'' K) (A : Subalgebra Λ K) (hA : A.FG) :
    (restrictSubalgebra (Λ'' := Λ'') A).FG := by
  classical
  obtain ⟨g, hg⟩ := H.fin
  obtain ⟨t, rfl⟩ := hA
  refine ⟨t ∪ g.image (fun b => algebraMap Λ K b), ?_⟩
  have himg : ∀ c : Λ, algebraMap Λ K c ∈
      Algebra.adjoin Λ'' ((t ∪ g.image (fun b => algebraMap Λ K b) : Finset K) : Set K) := by
    intro c
    have h2 : Submodule.span Λ'' ((fun b => algebraMap Λ K b) '' (g : Set Λ)) ≤
        Subalgebra.toSubmodule
          (Algebra.adjoin Λ'' ((t ∪ g.image (fun b => algebraMap Λ K b) : Finset K) : Set K)) := by
      rw [Submodule.span_le]
      intro y hy
      apply Algebra.subset_adjoin
      rw [Finset.coe_union, Finset.coe_image]
      exact Or.inr hy
    exact h2 (hg c)
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro y hy
    rw [Finset.coe_union, Finset.coe_image] at hy
    rcases hy with hy | ⟨b, -, rfl⟩
    · exact (Algebra.subset_adjoin hy : y ∈ Algebra.adjoin Λ (t : Set K))
    · exact (Algebra.adjoin Λ (t : Set K)).algebraMap_mem b
  · intro x hx
    refine adjoin_subset_of_algebraMap_mem _ himg (t : Set K) (fun y hy => Algebra.subset_adjoin ?_) x hx
    rw [Finset.coe_union]
    exact Or.inl hy

theorem fg_of_fg_restrictSubalgebra {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ]
    [Algebra Λ'' K] [IsScalarTower Λ'' Λ K] (A : Subalgebra Λ K) (hA : (restrictSubalgebra (Λ'' := Λ'') A).FG) : A.FG := by
  obtain ⟨t, ht⟩ := hA
  refine ⟨t, le_antisymm (Algebra.adjoin_le ?_) ?_⟩
  · intro y hy
    have hy' : y ∈ Algebra.adjoin Λ'' (t : Set K) := Algebra.subset_adjoin hy
    rw [ht] at hy'
    exact hy'
  · intro x hx
    have hx' : x ∈ restrictSubalgebra (Λ'' := Λ'') A := hx
    rw [← ht] at hx'
    exact (Algebra.adjoin_le (S := restrictSubalgebra (Λ'' := Λ'') (Algebra.adjoin Λ (t : Set K)))
      (fun y hy => (Algebra.subset_adjoin hy : y ∈ Algebra.adjoin Λ (t : Set K)))) hx'

theorem isNormalAffineChart_restrictSubalgebra_iff {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ]
    [Algebra Λ'' K] [IsScalarTower Λ'' Λ K] (H : IsFiniteLocalBaseChange Λ Λ'' K) (A : Subalgebra Λ K) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ↔ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (restrictSubalgebra (Λ'' := Λ'') A) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fg_restrictSubalgebra H A h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fg_of_fg_restrictSubalgebra A h1, h2, h3⟩

def restrictScalarsRingEquiv {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ]
    [Algebra Λ'' K] [IsScalarTower Λ'' Λ K] (A : Subalgebra Λ K) : A ≃+* (restrictSubalgebra (Λ'' := Λ'') A) where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem localizationAt_restrictSubalgebra {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ]
    [Algebra Λ'' K] [IsScalarTower Λ'' Λ K] (A : Subalgebra Λ K) (p : Ideal (restrictSubalgebra (Λ'' := Λ'') A)) :
    localizationAt (restrictSubalgebra (Λ'' := Λ'') A) p = restrictSubalgebra (localizationAt A (p.comap (restrictScalarsRingEquiv A))) := by
  have hS : ((restrictSubalgebra (Λ'' := Λ'') A : Set K) ∪ {x | ∃ b : restrictSubalgebra (Λ'' := Λ'') A, b ∉ p ∧ x = (b : K)⁻¹}) =
      ((A : Set K) ∪ {x | ∃ b : A, b ∉ p.comap (restrictScalarsRingEquiv A) ∧ x = (b : K)⁻¹}) := by
    apply Set.ext
    intro x
    constructor
    · rintro (h | ⟨b, hb, rfl⟩)
      · exact Or.inl h
      · refine Or.inr ⟨(restrictScalarsRingEquiv A).symm b, ?_, rfl⟩
        rw [Ideal.mem_comap, RingEquiv.apply_symm_apply]
        exact hb
    · rintro (h | ⟨b, hb, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨restrictScalarsRingEquiv A b, hb, rfl⟩
  show Algebra.adjoin Λ'' ((restrictSubalgebra (Λ'' := Λ'') A : Set K) ∪ {x | ∃ b : restrictSubalgebra (Λ'' := Λ'') A, b ∉ p ∧ x = (b : K)⁻¹}) =
    restrictSubalgebra (Algebra.adjoin Λ ((A : Set K) ∪ {x | ∃ b : A, b ∉ p.comap (restrictScalarsRingEquiv A) ∧ x = (b : K)⁻¹}))
  rw [hS]
  apply adjoin_eq_restrictSubalgebra_adjoin
  intro c
  exact Algebra.subset_adjoin (Or.inl (A.algebraMap_mem c))

theorem comap_comap_restrictScalarsRingEquiv {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ]
    [Algebra Λ'' K] [IsScalarTower Λ'' Λ K] (A : Subalgebra Λ K) (p : Ideal A) :
    (p.comap (restrictScalarsRingEquiv (Λ'' := Λ'') A).symm).comap (restrictScalarsRingEquiv A) = p := by
  ext x
  rw [Ideal.mem_comap, Ideal.mem_comap, RingEquiv.symm_apply_apply]

theorem spec_restrictSubalgebra {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ]
    [Algebra Λ'' K] [IsScalarTower Λ'' Λ K] (A : Subalgebra Λ K) : spec (restrictSubalgebra (Λ'' := Λ'') A) = spaceRestrictScalars (spec A) := by
  apply Set.ext
  intro R
  show (∃ p : Ideal (restrictSubalgebra (Λ'' := Λ'') A), p.IsPrime ∧ R = localizationAt (restrictSubalgebra (Λ'' := Λ'') A) p) ↔
    ∃ R' : Subalgebra Λ K, R' ∈ spec A ∧ restrictSubalgebra R' = R
  constructor
  · rintro ⟨p, hp, hR⟩
    exact ⟨localizationAt A (p.comap (restrictScalarsRingEquiv A)), ⟨_, Ideal.IsPrime.comap _, rfl⟩, by rw [hR, localizationAt_restrictSubalgebra A p]⟩
  · rintro ⟨R', ⟨p, hp, hR'⟩, hR⟩
    refine ⟨p.comap (restrictScalarsRingEquiv (Λ'' := Λ'') A).symm, Ideal.IsPrime.comap _, ?_⟩
    rw [localizationAt_restrictSubalgebra A, comap_comap_restrictScalarsRingEquiv, ← hR, hR']

end ChartRestrictScalars

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange.ChartRestrictScalars

theorem chartsRestrictScalars : ChartsRestrictScalars.{u} := by
  intro Λ Λ'' K _ _ _ _ _ _ _ H
  exact ⟨fun R => subalgebraAdjoin_restrictSubalgebra R, fun R hR => restrictSubalgebra_subalgebraAdjoin H R hR, fun A => isNormalAffineChart_restrictSubalgebra_iff H A,
    fun A => spec_restrictSubalgebra A, fun A hA => ⟨subalgebraAdjoin A, (restrictSubalgebra_subalgebraAdjoin H A hA.2.2).symm⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange
