import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.HeightPolynomialComap
open Polynomial

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BirationalHeight

theorem exists_poly_of_mem_adjoin_insert {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (x : S) (t : Set S) (y : S) (hy : y ∈ Algebra.adjoin R (insert x t)) :
    ∃ p : (Algebra.adjoin R t)[X], p.eval₂ (Algebra.adjoin R t).val.toRingHom x = y := by
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | hz
    · exact ⟨X, by simp⟩
    · exact ⟨C ⟨z, Algebra.subset_adjoin hz⟩, by simp⟩
  | algebraMap r => exact ⟨C (algebraMap R _ r), by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨p, rfl⟩ := hy
    obtain ⟨q, rfl⟩ := hz
    exact ⟨p + q, by simp⟩
  | mul y z _ _ hy hz =>
    obtain ⟨p, rfl⟩ := hy
    obtain ⟨q, rfl⟩ := hz
    exact ⟨p * q, by simp⟩

theorem height_le_height_comap_adjoin_finset_of_birational {R S : Type*} [CommRing R] [IsNoetherianRing R] [CommRing S]
    [IsDomain S] [Algebra R S]
    (hb : ∀ s : S, ∃ a b : R, algebraMap R S b ≠ 0 ∧ algebraMap R S b * s = algebraMap R S a)
    (t : Finset S) : ∀ (Q : Ideal (Algebra.adjoin R (t : Set S))) [Q.IsPrime],
    Q.height ≤ (Q.comap (algebraMap R _)).height := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro Q _
    refine height_le_of_adjoin_one (algebraMap R _) 0 ?_ 0 1 ?_ (by simp) Q
    · rintro ⟨y, hy⟩
      rw [Finset.coe_empty, Algebra.adjoin_empty, Algebra.mem_bot] at hy
      obtain ⟨r, rfl⟩ := hy
      exact ⟨C r, Subtype.ext (by simp)⟩
    · intro h
      have := congrArg Subtype.val h
      simp at this
  | insert x t _ ih =>
    intro Q hQ
    have hle : Algebra.adjoin R (t : Set S) ≤ Algebra.adjoin R ((insert x t : Finset S) : Set S) :=
      Algebra.adjoin_mono (by simp)
    have : IsNoetherianRing (Algebra.adjoin R (t : Set S)) :=
      isNoetherianRing_of_fg (Subalgebra.fg_adjoin_finset t)
    let T0 := Algebra.adjoin R (t : Set S)
    let T := Algebra.adjoin R ((insert x t : Finset S) : Set S)
    let i : T0 →+* T := (Subalgebra.inclusion hle).toRingHom
    have hxT : x ∈ T := Algebra.subset_adjoin (by simp)
    obtain ⟨a, b, hb0, hab⟩ := hb x
    have hstep := height_le_of_adjoin_one i ⟨x, hxT⟩ ?_ (algebraMap R T0 a) (algebraMap R T0 b)
      ?_ ?_ Q
    · refine hstep.trans ?_
      have := ih (Q.comap i)
      rw [Ideal.comap_comap] at this
      have hc : i.comp (algebraMap R T0) = algebraMap R T := by ext r; rfl
      rw [hc] at this
      exact this
    · rintro ⟨y, hy⟩
      change y ∈ Algebra.adjoin R ((insert x t : Finset S) : Set S) at hy
      rw [Finset.coe_insert] at hy
      obtain ⟨p, hp⟩ := exists_poly_of_mem_adjoin_insert x (t : Set S) y hy
      refine ⟨p, Subtype.ext ?_⟩
      change (T.val.toRingHom) (p.eval₂ i ⟨x, hxT⟩) = y
      rw [Polynomial.hom_eval₂, ← hp]
      rfl
    · intro h
      apply hb0
      have := congrArg Subtype.val h
      simpa [i] using this
    · apply Subtype.ext
      simpa [i] using hab

theorem height_le_height_comap_of_birational {R S : Type*} [CommRing R] [IsNoetherianRing R] [CommRing S]
    [IsDomain S] [Algebra R S] [hft : Algebra.FiniteType R S]
    (hb : ∀ s : S, ∃ a b : R, algebraMap R S b ≠ 0 ∧ algebraMap R S b * s = algebraMap R S a)
    (Q : Ideal S) [Q.IsPrime] : Q.height ≤ (Q.comap (algebraMap R S)).height := by
  obtain ⟨t, ht⟩ := hft.out
  let e : Algebra.adjoin R (t : Set S) ≃ₐ[R] S :=
    (Subalgebra.equivOfEq _ _ ht).trans Subalgebra.topEquiv
  set Q' := Q.comap (e : Algebra.adjoin R (t : Set S) →+* S)
  have : Q'.IsPrime := Ideal.comap_isPrime _ _
  have h := height_le_height_comap_adjoin_finset_of_birational hb t Q'
  have e1 : Q'.height = Q.height := by
    have := RingEquiv.height_map (e.toRingEquiv.symm) Q
    rw [← this, Ideal.map_symm]
    rfl
  have e2 : Q'.comap (algebraMap R _) = Q.comap (algebraMap R S) := by
    rw [Ideal.comap_comap]
    congr 1
  rwa [e1, e2] at h

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BirationalHeight
