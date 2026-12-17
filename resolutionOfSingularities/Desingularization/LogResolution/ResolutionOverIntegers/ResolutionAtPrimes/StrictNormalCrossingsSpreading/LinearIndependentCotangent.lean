import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionAtPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.QuasiProjectiveModification
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus

open IsLocalRing

def LinearIndependentCotangent {R : Type*} [CommRing R] [IsLocalRing R] {k : ℕ} (x : Fin k → R) : Prop :=
  (∀ i, x i ∈ maximalIdeal R) ∧
    ∀ r : Fin k → R, ∑ i, r i * x i ∈ maximalIdeal R ^ 2 → ∀ i, r i ∈ maximalIdeal R

theorem sum_residue_smul_toCotangent {R : Type*} [CommRing R] [IsLocalRing R] {k : ℕ} (x : Fin k → R)
    (hx : ∀ i, x i ∈ maximalIdeal R) (r : Fin k → R) :
    ∑ i, residue R (r i) • (maximalIdeal R).toCotangent ⟨x i, hx i⟩ =
      (maximalIdeal R).toCotangent ⟨∑ i, r i * x i,
        Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hx i)⟩ := by
  have h1 : ∀ i, residue R (r i) • (maximalIdeal R).toCotangent ⟨x i, hx i⟩ =
      (maximalIdeal R).toCotangent (r i • ⟨x i, hx i⟩) := by
    intro i
    change algebraMap R (ResidueField R) (r i) • _ = _
    rw [algebraMap_smul, map_smul]
  simp_rw [h1, ← map_sum]
  congr 1
  ext
  simp

theorem linearIndependent_toCotangent_iff {R : Type*} [CommRing R] [IsLocalRing R] {k : ℕ} (x : Fin k → R)
    (hx : ∀ i, x i ∈ maximalIdeal R) :
    LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent ⟨x i, hx i⟩) ↔
      LinearIndependentCotangent x := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h
    refine ⟨hx, fun r hr i => ?_⟩
    have := h (fun i => residue R (r i))
      (by rw [sum_residue_smul_toCotangent]; exact (Ideal.toCotangent_eq_zero _ _).mpr hr)
    exact (residue_eq_zero_iff _).mp (this i)
  · rintro ⟨-, h⟩ g hg i
    choose r hr using fun i => residue_surjective (R := R) (g i)
    have hg' : ∑ i, residue R (r i) • (maximalIdeal R).toCotangent ⟨x i, hx i⟩ = 0 := by
      simp_rw [hr]; exact hg
    rw [sum_residue_smul_toCotangent, Ideal.toCotangent_eq_zero] at hg'
    rw [← hr i]
    exact (residue_eq_zero_iff _).mpr (h r hg' i)

theorem mem_maximalIdeal_iff_of_surjective {B C : Type*} [CommRing B] [CommRing C] [IsLocalRing B] [IsLocalRing C]
    (φ : B →+* C) (hφ : Function.Surjective φ) (b : B) :
    b ∈ maximalIdeal B ↔ φ b ∈ maximalIdeal C := by
  have := IsLocalHom.of_surjective φ hφ
  rw [← Ideal.mem_comap, maximalIdeal_comap]

theorem map_maximalIdeal_sq_of_surjective {B C : Type*} [CommRing B] [CommRing C] [IsLocalRing B] [IsLocalRing C]
    (φ : B →+* C) (hφ : Function.Surjective φ) :
    (maximalIdeal B ^ 2).map φ = maximalIdeal C ^ 2 := by
  rw [Ideal.map_pow, map_maximalIdeal_of_surjective φ hφ]

theorem linearIndependentCotangent_map_ringEquiv {B C : Type*} [CommRing B] [CommRing C] [IsLocalRing B] [IsLocalRing C]
    (e : B ≃+* C) {k : ℕ} (x : Fin k → B) (h : LinearIndependentCotangent x) : LinearIndependentCotangent (fun i => e (x i)) := by
  have hφ : Function.Surjective (e : B →+* C) := e.surjective
  refine ⟨fun i => (mem_maximalIdeal_iff_of_surjective (e : B →+* C) hφ _).mp (h.1 i), fun r hr i => ?_⟩
  have h2 : e.symm (∑ i, r i * e (x i)) ∈ maximalIdeal B ^ 2 := by
    have := Ideal.mem_map_of_mem (e.symm : C →+* B) hr
    rwa [map_maximalIdeal_sq_of_surjective (e.symm : C →+* B) e.symm.surjective] at this
  have h3 := h.2 (fun i => e.symm (r i)) (by simpa [map_sum, map_mul] using h2) i
  have := (mem_maximalIdeal_iff_of_surjective (e : B →+* C) hφ _).mp h3
  simpa using this

theorem exists_isRegularParameterSystem_append {R : Type*} [CommRing R] [IsRegularLocalRing R] {k : ℕ} (x : Fin k → R)
    (h : LinearIndependentCotangent x) : ∃ (l : ℕ) (y : Fin l → R),
      Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R (k + l) (Fin.append x y) := by
  classical
  set toC := (maximalIdeal R).toCotangent
  let gx : Fin k → maximalIdeal R := fun i => ⟨x i, h.1 i⟩
  have hv : LinearIndependent (ResidueField R) (fun i => toC (gx i)) := (linearIndependent_toCotangent_iff x h.1).mpr h
  set W : Submodule (ResidueField R) (CotangentSpace R) :=
    Submodule.span (ResidueField R) (Set.range fun i => toC (gx i))
  set l := Module.finrank (ResidueField R) (CotangentSpace R ⧸ W)
  let b := Module.finBasis (ResidueField R) (CotangentSpace R ⧸ W)
  have hsurj : ∀ q : CotangentSpace R ⧸ W, ∃ u : maximalIdeal R, W.mkQ (toC u) = q := fun q => by
    obtain ⟨v, rfl⟩ := W.mkQ_surjective q
    obtain ⟨u, rfl⟩ := Ideal.toCotangent_surjective _ v
    exact ⟨u, rfl⟩
  choose w hw using fun j => hsurj (b j)
  let g : Fin (k + l) → maximalIdeal R := Fin.append gx w
  have hdim : ((k + l : ℕ) : WithBot ℕ∞) = ringKrullDim R := by
    rw [← (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance]
    have h1 := Submodule.finrank_quotient_add_finrank W
    have h2 : Module.finrank (ResidueField R) W = k := by
      rw [finrank_span_eq_card hv, Fintype.card_fin]
    congr 2
    omega
  refine ⟨l, fun j => (w j : R), ?_, hdim⟩
  have hgv : (Fin.append x (fun j => (w j : R))) = fun i => (g i : R) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      show x j = ((Fin.append gx w (Fin.castAdd l j) : maximalIdeal R) : R)
      rw [Fin.append_left]
    · simp only [Fin.append_right]
      show (w j : R) = ((Fin.append gx w (Fin.natAdd k j) : maximalIdeal R) : R)
      rw [Fin.append_right]
  rw [hgv]
  have hspan : Submodule.span (ResidueField R) (toC '' Set.range g) = ⊤ := by
    rw [eq_top_iff]
    intro u _
    set S := Submodule.span (ResidueField R) (toC '' Set.range g)
    have hWS : W ≤ S := Submodule.span_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨g (Fin.castAdd l i), ⟨_, rfl⟩, by simp [g]⟩)
    have hwS : ∀ j, toC (w j) ∈ S := fun j =>
      Submodule.subset_span ⟨g (Fin.natAdd k j), ⟨_, rfl⟩, by simp [g]⟩
    have hu := b.sum_repr (W.mkQ u)
    have hmem : u - ∑ j, (b.repr (W.mkQ u) j) • toC (w j) ∈ W := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change W.mkQ (u - ∑ j, (b.repr (W.mkQ u) j) • toC (w j)) = 0
      rw [map_sub, map_sum]
      simp_rw [map_smul, hw]
      rw [hu, sub_self]
    have := S.add_mem (hWS hmem)
      (S.sum_mem (t := Finset.univ) fun j _ => S.smul_mem (b.repr (W.mkQ u) j) (hwS j))
    simpa using this
  rw [CotangentSpace.span_image_eq_top_iff] at hspan
  have := congrArg (Submodule.map (maximalIdeal R).subtype) hspan
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at this
  exact this

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus
