import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FaceRetraction
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace MonomialMaximalIdeal
open IsLocalRing

universe u

section
variable {R O : Type*} [CommRing R] [CommRing O] [IsLocalRing R] [IsLocalRing O] (φ : R →+* O) [IsLocalHom φ]

theorem map_maximalIdeal_le : (maximalIdeal R).map φ ≤ maximalIdeal O := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
  intro h
  exact (mem_nonunits_iff.1 ((mem_maximalIdeal x).1 hx)) ((isUnit_map_iff φ x).1 h)

theorem mem_maximalIdeal_of_map_mem (x : R) (h : φ x ∈ maximalIdeal O) : x ∈ maximalIdeal R := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 h)) (hu.map φ)

theorem maximalIdeal_le_of_le_sup_sq [IsNoetherianRing O] (I : Ideal O) (h : maximalIdeal O ≤ I ⊔ maximalIdeal O ^ 2) : maximalIdeal O ≤ I := by
  have hfg : (maximalIdeal O).FG := IsNoetherian.noetherian _
  have hjac : maximalIdeal O ≤ (⊥ : Ideal O).jacobson := (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg hjac ?_
  rwa [Ideal.smul_eq_mul, ← pow_two]

theorem mem_maximalIdeal_of_sub_mem_sq {x : R} {o : O} (ho : o ∈ maximalIdeal O) (hx : φ x - o ∈ maximalIdeal O ^ 2) :
    x ∈ maximalIdeal R := by
  apply mem_maximalIdeal_of_map_mem φ
  have h := Ideal.add_mem _ ho (Ideal.pow_le_self two_ne_zero hx)
  rwa [add_sub_cancel] at h

variable [IsNoetherianRing O] (happ : ∀ o : O, ∃ x : R, φ x - o ∈ maximalIdeal O ^ 2)
include happ

theorem map_maximalIdeal_eq : (maximalIdeal R).map φ = maximalIdeal O := by
  refine le_antisymm (map_maximalIdeal_le φ) (maximalIdeal_le_of_le_sup_sq _ fun o ho => ?_)
  obtain ⟨x, hx⟩ := happ o
  have hxm := mem_maximalIdeal_of_sub_mem_sq φ ho hx
  rw [show o = φ x - (φ x - o) by ring]
  exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem φ hxm)) (Ideal.mem_sup_right hx)

theorem exists_sup_span_eq_maximalIdeal_of_flat (hf : φ.Flat) (J : Ideal R) (hJ : J ≤ maximalIdeal R) {c : ℕ} (y' : Fin c → O)
    (hy' : ∀ i, y' i ∈ maximalIdeal O) (hm : maximalIdeal O ≤ J.map φ ⊔ Ideal.span (Set.range y')) :
    ∃ y : Fin c → R, J ⊔ Ideal.span (Set.range y) = maximalIdeal R := by
  choose y hy using fun i => happ (y' i)
  have hyM : ∀ i, y i ∈ maximalIdeal R := fun i => mem_maximalIdeal_of_sub_mem_sq φ (hy' i) (hy i)
  refine ⟨y, le_antisymm (sup_le hJ (Ideal.span_le.2 (Set.range_subset_iff.2 hyM))) ?_⟩
  intro x hx
  apply MonomialIdealExpansion.mem_of_map_mem_map_of_flat φ hf
  have hmO : maximalIdeal O ≤ (J ⊔ Ideal.span (Set.range y)).map φ := by
    apply maximalIdeal_le_of_le_sup_sq
    intro o ho
    refine (show J.map φ ⊔ Ideal.span (Set.range y') ≤ (J ⊔ Ideal.span (Set.range y)).map φ ⊔ maximalIdeal O ^ 2
      from sup_le ?_ ?_) (hm ho)
    · exact (Ideal.map_mono le_sup_left).trans le_sup_left
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [show y' i = φ (y i) - (φ (y i) - y' i) by ring]
      exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem φ
        (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)))) (Ideal.mem_sup_right (hy i))
  exact hmO (map_maximalIdeal_le φ (Ideal.mem_map_of_mem φ hx))

end

section
variable {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
  [IsNoetherianRing B]

theorem ringKrullDim_eq_of_map_maximalIdeal_eq (hDF : RingKrullDimEqAddClosedFiberOfFlat.{u}) (f : A →+* B) [IsLocalHom f] (hf : f.Flat)
    (hm : (maximalIdeal A).map f = maximalIdeal B) : ringKrullDim A = ringKrullDim B := by
  let _ := f.toAlgebra
  have : IsLocalHom (algebraMap A B) := ‹IsLocalHom f›
  have : Module.Flat A B := hf
  have h := hDF A B
  have hm' : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B := hm
  have h0 : ringKrullDim (B ⧸ (maximalIdeal A).map (algebraMap A B)) = 0 := by
    rw [hm']
    exact ringKrullDim_eq_zero_of_isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 (maximalIdeal.isMaximal B))
  rw [h0, add_zero] at h
  exact h.symm

theorem isUnit_quotient_mk_iff (I : Ideal A) (hI : I ≤ maximalIdeal A) (y : A) :
    IsUnit (Ideal.Quotient.mk I y) ↔ IsUnit y := by
  refine ⟨fun hu => ?_, fun hu => hu.map _⟩
  by_contra hy
  obtain ⟨b, hb⟩ := hu.exists_right_inv
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at hb
  have h1 : y * b' - 1 ∈ maximalIdeal A := hI hb
  have h2 : y * b' ∈ maximalIdeal A :=
    Ideal.mul_mem_right _ _ ((mem_maximalIdeal _).2 (mem_nonunits_iff.2 hy))
  have h3 : (1 : A) ∈ maximalIdeal A := by simpa using (maximalIdeal A).sub_mem h2 h1
  exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 h3)

theorem isLocalRing_quotient (I : Ideal A) (hI : I ≤ maximalIdeal A) : IsLocalRing (A ⧸ I) := by
  haveI : Nontrivial (A ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hI)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

theorem ringKrullDim_quotient_eq_of_map_maximalIdeal_eq (hDF : RingKrullDimEqAddClosedFiberOfFlat.{u}) (f : A →+* B) [IsLocalHom f] (hf : f.Flat)
    (hm : (maximalIdeal A).map f = maximalIdeal B) (J : Ideal A) (hJ : J ≤ maximalIdeal A) :
    ringKrullDim (A ⧸ J) = ringKrullDim (B ⧸ J.map f) := by
  have hJB : J.map f ≤ maximalIdeal B := (Ideal.map_mono hJ).trans hm.le
  haveI := isLocalRing_quotient J hJ
  haveI := isLocalRing_quotient (J.map f) hJB
  let g : A ⧸ J →+* B ⧸ J.map f := Ideal.quotientMap (J.map f) f Ideal.le_comap_map
  haveI : IsLocalHom g := by
    refine ⟨fun a ha => ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    have h1 : g (Ideal.Quotient.mk J x) = Ideal.Quotient.mk _ (f x) := Ideal.quotientMap_mk
    rw [h1, isUnit_quotient_mk_iff _ hJB] at ha
    exact (isUnit_quotient_mk_iff J hJ x).2 ((isUnit_map_iff f x).1 ha)
  have hg : g.Flat := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FaceRetraction.flat_quotientMap_map f J hf
  haveI : IsLocalHom (Ideal.Quotient.mk J) := ⟨fun a ha => (isUnit_quotient_mk_iff J hJ a).1 ha⟩
  have hmg : (maximalIdeal (A ⧸ J)).map g = maximalIdeal (B ⧸ J.map f) := by
    refine le_antisymm (map_maximalIdeal_le g) ?_
    intro o ho
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective o
    have hb : b ∈ maximalIdeal B := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 ho)) (hu.map _)
    rw [← hm] at hb
    have h2 := Ideal.mem_map_of_mem (Ideal.Quotient.mk (J.map f)) hb
    rw [Ideal.map_map, ← Ideal.quotientMap_comp_mk Ideal.le_comap_map, ← Ideal.map_map] at h2
    exact Ideal.map_mono (map_maximalIdeal_le (Ideal.Quotient.mk J)) h2
  exact ringKrullDim_eq_of_map_maximalIdeal_eq hDF g hg hmg

end

end MonomialMaximalIdeal
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
