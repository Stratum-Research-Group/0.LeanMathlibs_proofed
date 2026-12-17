import Desingularization.SemistableReduction.LogChartAlgebra.KrullAkizuki
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.Statements
universe u

namespace Desingularization.FunctorialResolution.FormalTubes.ArcLifting

open IsLocalRing

theorem exists_constant_sub_mem_maximalIdeal {κ A V : Type u} [Field κ] [IsAlgClosed κ] [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsNoetherianRing A] [Ring.KrullDimLE 1 A] [Algebra κ A] [CommRing V] [IsDomain V] [IsLocalRing V]
    [Algebra κ V] (ι : A →ₐ[κ] V) (hι : Function.Injective ι)
    (hfr : ∀ b : V, ∃ c d : A, d ≠ 0 ∧ ι d * b = ι c)
    (hloc : ∀ x ∈ maximalIdeal A, ι x ∈ maximalIdeal V)
    (hκ : ∀ x : A, ∃ c : κ, x - algebraMap κ A c ∈ maximalIdeal A) (a : A) (ha0 : a ≠ 0)
    (ha : a ∈ maximalIdeal A) :
    ∀ v : V, ∃ c : κ, v - algebraMap κ V c ∈ maximalIdeal V := by
  classical
  obtain ⟨m, hm0⟩ := Desingularization.SemistableReduction.BirationalAlgebra.ValuativeCriterion.exists_pow_mul_eq_pow_succ_mul_add (ι : A →+* V) hι hfr a ha0 ha
  have hm : ∀ b : V, ∃ (b' : V) (u : A), ι a ^ m * b = ι a ^ (m + 1) * b' + ι u := hm0
  set N : Ideal A := Ideal.comap (ι : A →+* V) (Ideal.span {ι a ^ m}) with hN
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian N : N.FG)
  have hgen : ∀ g ∈ s, ∃ h : V, ι g = ι a ^ m * h := by
    intro g hg
    have : g ∈ N := hs ▸ Ideal.subset_span hg
    obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 this)
    exact ⟨h, hh.symm.trans (mul_comm _ _)⟩
  choose! h hh using hgen
  have ham : ι a ^ m ≠ 0 := pow_ne_zero _ (fun e => ha0 (hι (by rw [e, map_zero])))
  have key : ∀ v : V, _root_.IsLocalRing.residue V v ∈
      Submodule.span κ ((fun g => _root_.IsLocalRing.residue V (h g)) '' (s : Set A)) := by
    intro v
    obtain ⟨b', u, hu⟩ := hm v
    have huN : u ∈ N := by
      refine Ideal.mem_comap.2 (Ideal.mem_span_singleton'.2 ⟨v - ι a * b', ?_⟩)
      change (v - ι a * b') * ι a ^ m = ι u
      linear_combination hu
    rw [← hs] at huN
    obtain ⟨f, -, hf⟩ := (Submodule.mem_span_finset).1 huN
    have hv : v - ι a * b' = ∑ g ∈ s, ι (f g) * h g := by
      apply mul_left_cancel₀ ham
      have e1 : ι a ^ m * (v - ι a * b') = ι u := by linear_combination hu
      rw [e1, ← hf, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [smul_eq_mul, map_mul, hh g hg]; ring
    have hr : ∀ g, ∃ c : κ, ι (f g) - algebraMap κ V c ∈ maximalIdeal V := by
      intro g
      obtain ⟨c, hc⟩ := hκ (f g)
      refine ⟨c, ?_⟩
      have := hloc _ hc
      rwa [map_sub, AlgHom.commutes] at this
    choose c hc using hr
    have hres : _root_.IsLocalRing.residue V v = ∑ g ∈ s, c g • _root_.IsLocalRing.residue V (h g) := by
      have e2 : v = ι a * b' + ∑ g ∈ s, ι (f g) * h g := by rw [← hv]; ring
      have hia : _root_.IsLocalRing.residue V (ι a) = 0 := (residue_eq_zero_iff _).2 (hloc a ha)
      rw [e2, map_add, map_mul, hia, zero_mul, zero_add, map_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      have : _root_.IsLocalRing.residue V (ι (f g)) = _root_.IsLocalRing.residue V (algebraMap κ V (c g)) := by
        rw [← sub_eq_zero, ← map_sub]; exact (residue_eq_zero_iff _).2 (hc g)
      rw [map_mul, this, Algebra.smul_def]
      rfl
    rw [hres]
    exact Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hg, rfl⟩)
  have hfin : Module.Finite κ (ResidueField V) := by
    refine ⟨(Submodule.fg_def).2 ⟨(fun g => _root_.IsLocalRing.residue V (h g)) '' (s : Set A), s.finite_toSet.image _, ?_⟩⟩
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨v, rfl⟩ := residue_surjective x
    exact key v
  have hint : Algebra.IsIntegral κ (ResidueField V) := inferInstance
  have hsurj := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := κ) (K := ResidueField V)).2
  intro v
  obtain ⟨c, hc⟩ := hsurj (_root_.IsLocalRing.residue V v)
  refine ⟨c, (residue_eq_zero_iff _).1 ?_⟩
  rw [map_sub, ← hc]
  simp [IsScalarTower.algebraMap_apply κ V (ResidueField V)]

end Desingularization.FunctorialResolution.FormalTubes.ArcLifting
