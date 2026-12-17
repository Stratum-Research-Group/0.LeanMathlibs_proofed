import Foliation.Curves.LocalToGlobal.CotangentQuotientConnection
import Foliation.Statement.LocalUniformizationAfterFiniteGaloisExtensionRankOne

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing

section Local

variable {R : Type*} [CommRing R] [IsLocalRing R]

theorem linearIndependent_cotangent_of_coeff_mem_maximalIdeal {r : ℕ} (u : Fin r → R) (hu : ∀ i, u i ∈ maximalIdeal R)
    (hcrit : ∀ c : Fin r → R, (∑ i, c i * u i) ∈ maximalIdeal R ^ 2 → ∀ i, c i ∈ maximalIdeal R) :
    LinearIndependent (ResidueField R) fun i => (maximalIdeal R).toCotangent ⟨u i, hu i⟩ := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  let c : Fin r → R := fun i => Function.surjInv residue_surjective (g i)
  have hc : ∀ i, residue R (c i) = g i := fun i => Function.surjInv_eq residue_surjective _
  have h1 : (maximalIdeal R).toCotangent (∑ i, c i • (⟨u i, hu i⟩ : maximalIdeal R)) = 0 := by
    rw [toCotangent_sum_smul u hu c]
    simp only [hc]; exact hg
  rw [Ideal.toCotangent_eq_zero] at h1
  have h2 : (∑ i, c i * u i) ∈ maximalIdeal R ^ 2 := by
    have : ((∑ i, c i • (⟨u i, hu i⟩ : maximalIdeal R) : maximalIdeal R) : R) = ∑ i, c i * u i := by
      simp [smul_eq_mul]
    rw [← this]; exact h1
  rw [← hc i, residue_eq_zero_iff]
  exact hcrit c h2 i

end Local

section Equiv

variable {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]

theorem ringEquiv_mem_maximalIdeal_iff (e : A ≃+* B) (x : A) : e x ∈ maximalIdeal B ↔ x ∈ maximalIdeal A := by
  rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
  exact not_congr (MulEquiv.isUnit_map (e : A ≃* B))

theorem map_maximalIdeal_ringEquiv (e : A ≃+* B) : (maximalIdeal A).map e = maximalIdeal B := by
  ext y
  rw [Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (ringEquiv_mem_maximalIdeal_iff e x).mpr hx
  · intro hy; exact ⟨e.symm y, (ringEquiv_mem_maximalIdeal_iff e _).mp (by simpa using hy), by simp⟩

theorem ringEquiv_mem_maximalIdeal_sq_iff (e : A ≃+* B) (x : A) : e x ∈ maximalIdeal B ^ 2 ↔ x ∈ maximalIdeal A ^ 2 := by
  rw [← map_maximalIdeal_ringEquiv e, ← Ideal.map_pow, Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨x', hx', hxx⟩; rwa [e.injective hxx] at hx'
  · intro hx; exact ⟨x, hx, rfl⟩

theorem coeff_mem_maximalIdeal_of_ringEquiv (e : A ≃+* B) {r : ℕ} (u : Fin r → A)
    (hcrit : ∀ c : Fin r → A, (∑ i, c i * u i) ∈ maximalIdeal A ^ 2 → ∀ i, c i ∈ maximalIdeal A) :
    ∀ c : Fin r → B, (∑ i, c i * e (u i)) ∈ maximalIdeal B ^ 2 → ∀ i, c i ∈ maximalIdeal B := by
  intro c hc i
  have h1 : (∑ i, c i * e (u i)) = e (∑ i, e.symm (c i) * u i) := by simp [map_sum]
  rw [h1, ringEquiv_mem_maximalIdeal_sq_iff] at hc
  have := hcrit _ hc i
  rw [← ringEquiv_mem_maximalIdeal_iff e] at this
  simpa using this

variable {k : Type*} [CommRing k] [Algebra k A] [Algebra k B]

theorem isGood_of_algEquiv (e : A ≃ₐ[k] B) (VA : Derivation k A A) (VB : Derivation k B B)
    (h : ∀ a, VB (e a) = e (VA a)) (hg : Statement.RankOne.IsLogCanonical k VA) : Statement.RankOne.IsLogCanonical k VB := by
  have hit : ∀ (N : ℕ) (a : A), (⇑VB)^[N] (e a) = e ((⇑VA)^[N] a) := by
    intro N
    induction N with
    | zero => intro a; rfl
    | succ N ih => intro a; rw [Function.iterate_succ_apply', ih, h, ← Function.iterate_succ_apply' (⇑VA)]
  rcases hg with ⟨s, hs⟩ | hg
  · left
    refine ⟨e s, ?_⟩
    rw [h]
    exact fun hm => hs ((ringEquiv_mem_maximalIdeal_iff (e : A ≃+* B) _).mp hm)
  · right
    intro N
    obtain ⟨z, hz, hz2⟩ := hg N
    refine ⟨e z, (ringEquiv_mem_maximalIdeal_iff (e : A ≃+* B) z).mpr hz, ?_⟩
    rw [hit]
    exact fun hm => hz2 ((ringEquiv_mem_maximalIdeal_sq_iff (e : A ≃+* B) _).mp hm)

end Equiv

section Fields

theorem adjoin_intermediateField_eq_adjoin_image {k K E : Type*} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
    (F : IntermediateField k E) (ι : K →ₐ[k] E) (hF : ∀ x, x ∈ F ↔ ∃ a, ι a = x) (T : Set E) :
    letI : Algebra K E := ι.toRingHom.toAlgebra
    ((IntermediateField.adjoin F T : IntermediateField F E) : Set E) =
      ((IntermediateField.adjoin K T : IntermediateField K E) : Set E) := by
  letI : Algebra K E := ι.toRingHom.toAlgebra
  have h1 := IntermediateField.adjoin_toSubfield F T
  have h2 := IntermediateField.adjoin_toSubfield K T
  have hr : Set.range (algebraMap F E) = Set.range (algebraMap K E) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨a, ha⟩ := (hF y).mp y.2
      exact ⟨a, ha⟩
    · rintro ⟨a, rfl⟩
      exact ⟨⟨ι a, (hF _).mpr ⟨a, rfl⟩⟩, rfl⟩
  have : (IntermediateField.adjoin F T).toSubfield = (IntermediateField.adjoin K T).toSubfield := by
    rw [h1, h2, hr]
  exact congrArg (fun s : Subfield E => (s : Set E)) this

theorem isIntegral_map_iff_of_algHom {k K L E : Type*} [Field k] [Field K] [Field L] [Field E] [Algebra k K]
    [Algebra K L] [Algebra k L] [IsScalarTower k K L] [Algebra K E] [Algebra k E] [IsScalarTower k K E]
    (O : Subalgebra k K) (j : L →ₐ[K] E) (x : L) :
    IsIntegral (O.map (IsScalarTower.toAlgHom k K L)) x ↔
      IsIntegral (O.map (IsScalarTower.toAlgHom k K E)) (j x) := by
  set OL := O.map (IsScalarTower.toAlgHom k K L)
  set OE := O.map (IsScalarTower.toAlgHom k K E)
  let φ : OL ≃+* OE :=
    ((Subalgebra.equivMapOfInjective O (IsScalarTower.toAlgHom k K L) (algebraMap K L).injective).symm.trans
      (Subalgebra.equivMapOfInjective O (IsScalarTower.toAlgHom k K E) (algebraMap K E).injective)).toRingEquiv
  have hφ : ∀ z : OL, ((φ z : OE) : E) = j (z : L) := by
    intro z
    obtain ⟨a, ha, hz⟩ := Subalgebra.mem_map.mp z.2
    have hz' : z = (Subalgebra.equivMapOfInjective O (IsScalarTower.toAlgHom k K L)
        (algebraMap K L).injective) ⟨a, ha⟩ := Subtype.ext hz.symm
    rw [hz']
    have e1 : φ ((Subalgebra.equivMapOfInjective O (IsScalarTower.toAlgHom k K L) (algebraMap K L).injective) ⟨a, ha⟩)
        = (Subalgebra.equivMapOfInjective O (IsScalarTower.toAlgHom k K E) (algebraMap K E).injective) ⟨a, ha⟩ := by
      simp [φ]
    rw [e1]
    change (algebraMap K E a) = j (algebraMap K L a)
    rw [j.commutes]
  have hcomp : (algebraMap OE E).comp (φ : OL →+* OE) = (j : L →+* E).comp (algebraMap OL L) := by
    ext z; exact hφ z
  constructor
  · intro hx
    exact IsIntegral.map_of_comp_eq (φ : OL →+* OE) (j : L →+* E) hcomp hx
  · rintro ⟨p, hp, hpx⟩
    refine ⟨p.map (φ.symm : OE →+* OL), hp.map _, ?_⟩
    apply j.toRingHom.injective
    rw [map_zero, Polynomial.hom_eval₂, ← RingHom.coe_coe j.toRingHom]
    have h2 : (j.toRingHom).comp (algebraMap OL L) = (algebraMap OE E).comp (φ : OL →+* OE) := hcomp.symm
    rw [h2, ← Polynomial.eval₂_map, Polynomial.map_map]
    have h3 : (φ : OL →+* OE).comp (φ.symm : OE →+* OL) = RingHom.id OE := by
      ext z; simp
    rw [h3, Polynomial.map_id]
    exact hpx

end Fields

end Foliation.Curves.LocalToGlobal
