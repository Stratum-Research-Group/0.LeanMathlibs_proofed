import Foliation.AllRanks.Global.FieldCriterion.RootsOfUnitsByInduction
import Foliation.AllRanks.Global.Stages.AdjoinRootUnitEtale
import Foliation.AllRanks.Global.Stages.UnitIdealLocusEtaleChart
import Foliation.AllRanks.Global.InvariantIdeals.LocalizationAwayLemmas
import Foliation.Compat.Algebra.ChartSpectrumBasics

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isNormalDomE_of_isIntegrallyClosed_of_fg (R : Subalgebra k E) (hfg : R.FG) (hR : IsIntegrallyClosed R) :
    Stages.IsNormalDomE R := by
  refine ⟨hfg, ?_⟩
  rintro x ⟨a, ha, b, hb, hb0, rfl⟩ hint
  have hinj : Function.Injective (Algebra.ofId R E) := Subtype.val_injective
  let φ : FractionRing R →ₐ[R] E := IsFractionRing.liftAlgHom (K := FractionRing R) (g := Algebra.ofId R E) hinj
  have hbR : (⟨b, hb⟩ : R) ∈ nonZeroDivisors R :=
    mem_nonZeroDivisors_of_ne_zero (fun h => hb0 (congrArg Subtype.val h))
  let z : FractionRing R := IsLocalization.mk' (FractionRing R) (⟨a, ha⟩ : R) ⟨⟨b, hb⟩, hbR⟩
  have hφz : φ z = a / b := by
    simp only [z, φ, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_mk']
    rfl
  have hzi : IsIntegral R z := by
    rw [← isIntegral_algHom_iff φ φ.toRingHom.injective, hφz]; exact hint
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff (FractionRing R)).mp hR hzi
  have hyE : (y : E) = a / b := by
    rw [← hφz, ← hy]; exact (φ.commutes y).symm
  rw [← hyE]; exact y.2

theorem mem_idealSet_iff_mem_ideal {B : Subalgebra k E} (Q : Ideal B) {z : E} (hz : z ∈ B) :
    z ∈ Stages.idealSet Q ↔ (⟨z, hz⟩ : B) ∈ Q := by
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ht
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_subalgebra_of_mem_idealSet {B : Subalgebra k E} (Q : Ideal B) {z : E} (h : z ∈ Stages.idealSet Q) : z ∈ B := by
  obtain ⟨t, -, rfl⟩ := h; exact t.2

theorem mul_mem_idealSet_iff_of_not_mem {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) {x z : E} (hx : x ∈ B) (hz : z ∈ B)
    (hxQ : x ∉ Stages.idealSet Q) : x * z ∈ Stages.idealSet Q ↔ z ∈ Stages.idealSet Q := by
  rw [mem_idealSet_iff_mem_ideal Q (B.mul_mem hx hz), mem_idealSet_iff_mem_ideal Q hz]
  rw [mem_idealSet_iff_mem_ideal Q hx] at hxQ
  have he : (⟨x * z, B.mul_mem hx hz⟩ : B) = ⟨x, hx⟩ * ⟨z, hz⟩ := rfl
  rw [he]
  constructor
  · intro h; exact (hQ.mem_or_mem h).resolve_left hxQ
  · intro h; exact Q.mul_mem_left _ h

theorem pow_not_mem_idealSet_of_isPrime {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) {x : E} (hx : x ∈ B)
    (hxQ : x ∉ Stages.idealSet Q) (n : ℕ) : x ^ n ∉ Stages.idealSet Q := by
  rw [mem_idealSet_iff_mem_ideal Q (B.pow_mem hx n)]
  rw [mem_idealSet_iff_mem_ideal Q hx] at hxQ
  have he : (⟨x ^ n, B.pow_mem hx n⟩ : B) = (⟨x, hx⟩ : B) ^ n := rfl
  rw [he]
  exact fun h => hxQ (hQ.mem_of_pow_mem n h)

end Foliation.AllRanks.Global.FieldCriterion

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (X : Model k K) (π : IdealSheaf k K)

theorem unitRootInCompatibleNbhd_holds : UnitRootInCompatibleNbhd K X π := by
  intro hk h0 hE halg Y hY y hy B Q N B'' Q'' hc u n w hu hn hw
  haveI : CharZero k := h0
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hNy, hQ''p, hBB'', hNAB'', hB''n, htrQ, hEtB, htrN⟩ := hc
  have hyB : y ∈ spec N.piece := hNy.1

  obtain ⟨f, hfB, hfU, hle⟩ := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_le_away_of_fg (B := Algebra.adjoin k (({u, u⁻¹} : Finset K) : Set K))
    hyB ⟨{u, u⁻¹}, rfl⟩ (by
      rw [Algebra.adjoin_le_iff]
      intro z hz
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hu.1
      · exact hu.2.2)
  have huA : u ∈ Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f := hle (Algebra.subset_adjoin (by simp))
  have huA' : u⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f := hle (Algebra.subset_adjoin (by simp))
  have hf0 : f ≠ 0 := hfU.2.1
  have hf0E : (f : E) ≠ 0 := by exact_mod_cast hf0
  have hfA : (f : E) ∈ N.etaleRing := N.piece_le_etaleRing (mem_toE hfB)
  have hfB'' : (f : E) ∈ B'' := hNAB'' hfA
  have hB'ch := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isChart_away_and_spec_away_eq N.isChart_piece hfB hf0
  have hEt1 : InvariantIdeals.IsEtaleOver (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f)) (Stages.awayE N.etaleRing (f : E)) := by
    rw [toE_away K N.piece f]
    exact isEtaleOver_awayIn ⟨N.piece_le_etaleRing, N.etale⟩ (mem_toE hfB) hf0E

  have huE : ((u : K) : E) ∈ Stages.awayE N.etaleRing (f : E) := hEt1.1 (mem_toE huA)
  have huE' : ((u : K) : E)⁻¹ ∈ Stages.awayE N.etaleRing (f : E) := by
    have e : ((u : K) : E)⁻¹ = ((u⁻¹ : K) : E) := (map_inv₀ K.val u).symm
    rw [e]; exact hEt1.1 (mem_toE huA')
  have hNAn : Stages.IsNormalDomE N.etaleRing := isNormalDomE_of_isIntegrallyClosed_of_fg N.etaleRing (InvariantIdeals.etaleNeighborhood_fg N) N.isIntegrallyClosed
  have hA1n : Stages.IsNormalDomE (Stages.awayE N.etaleRing (f : E)) := Stages.CentreLocus.isNormalDomE_awayE hNAn hfA hf0E
  obtain ⟨hEt2, hA2n⟩ := Stages.adjoinUnitRootEtaleNormal k E (Stages.awayE N.etaleRing (f : E)) ((u : K) : E) w n hA1n huE huE' hn hw
  set A2 : Subalgebra k E := Algebra.adjoin k ((Stages.awayE N.etaleRing (f : E) : Set E) ∪ {w}) with hA2def
  obtain ⟨hle2, hEt12⟩ := Stages.CentreLocus.isEtaleOver_trans ⟨hEt1.1, hEt1.2⟩ hEt2
  let N' : InvariantIdeals.EtaleNeighborhood K Y :=
    { piece := Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f
      etaleRing := A2
      isChart_piece := hB'ch.1
      spec_piece_subset := fun R' hR' => by
        rw [hB'ch.2] at hR'
        exact N.spec_piece_subset hR'.1
      piece_le_etaleRing := hle2
      etale := hEt12
      isIntegrallyClosed := Stages.isIntegrallyClosed_of_isNormalDomE A2 hA2n }

  have hB1n : Stages.IsNormalDomE (Stages.awayE B'' (f : E)) := Stages.CentreLocus.isNormalDomE_awayE hB''n hfB'' hf0E
  have hA1B1 : Stages.awayE N.etaleRing (f : E) ≤ Stages.awayE B'' (f : E) := Stages.CentreLocus.awayE_mono hNAB'' _
  obtain ⟨hEt3, hB3n⟩ := Stages.adjoinUnitRootEtaleNormal k E (Stages.awayE B'' (f : E)) ((u : K) : E) w n hB1n (hA1B1 huE)
    (hA1B1 huE') hn hw
  set B3 : Subalgebra k E := Algebra.adjoin k ((Stages.awayE B'' (f : E) : Set E) ∪ {w}) with hB3def
  have hB1B3 : Stages.awayE B'' (f : E) ≤ B3 := fun z hz => Algebra.subset_adjoin (Or.inl hz)
  have hB''B1 : B'' ≤ Stages.awayE B'' (f : E) := Stages.subalgebra_le_awayE B'' _
  have hA2B3 : A2 ≤ B3 := Algebra.adjoin_mono (Set.union_subset_union_left _ hA1B1)
  have hwB3 : w ∈ B3 := Algebra.subset_adjoin (Or.inr rfl)

  have hint : ∀ z ∈ B3, IsIntegral (Stages.awayE B'' (f : E)) z := by
    intro z hz
    have hsub : B3 ≤ (integralClosure (Stages.awayE B'' (f : E)) E).restrictScalars k := by
      rw [hB3def, Algebra.adjoin_le_iff]
      rintro x (hx | hx)
      · exact isIntegral_algebraMap (x := (⟨x, hx⟩ : Stages.awayE B'' (f : E)))
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        exact Stages.isIntegral_of_pow_succ_mem _ _ w m (hA1B1 huE) hw
    exact hsub hz

  have hfQ'' : (⟨(f : E), hfB''⟩ : B'') ∉ Q'' := by
    intro hm
    have h1 := (htrN f hfB).1 ⟨_, hm, rfl⟩
    exact h1.2 hfU
  obtain ⟨hq1, hq1iff⟩ := InvariantIdeals.isPrime_map_awayIn Q'' hQ''p hfB'' hf0E hfQ''
  obtain ⟨Q₃, hQ₃, hQ₃iff⟩ := exists_prime_over_of_le_of_integral hB1B3 hint _ hq1

  have htr3 : ∀ z : E, z ∈ B'' → (z ∈ Stages.idealSet Q₃ ↔ z ∈ Stages.idealSet Q'') := by
    intro z hz
    rw [mem_idealSet_iff_mem_ideal Q₃ (hB1B3 (hB''B1 hz)), mem_idealSet_iff_mem_ideal Q'' hz]
    have h1 := hQ₃iff ⟨z, hB''B1 hz⟩
    have h2 := hq1iff ⟨z, hB''B1 hz⟩ 0 (by simpa using hz)
    simp only [pow_zero, one_mul] at h2
    exact h1.trans h2
  have hfQ₃ : (f : E) ∉ Stages.idealSet Q₃ := by
    rw [htr3 _ hfB'', mem_idealSet_iff_mem_ideal Q'' hfB'']; exact hfQ''
  have hfB3 : (f : E) ∈ B3 := hB1B3 (hB''B1 hfB'')

  have htrN' : ∀ b : K, b ∈ N'.piece → (((b : K) : E) ∈ Stages.idealSet Q₃ ↔ b ∈ nonUnits y) := by
    intro b hb
    obtain ⟨m, hm⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.mem_away_iff hfB hf0).1 hb
    have hyB' : y ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f) := by rw [hB'ch.2]; exact ⟨hyB, hfU⟩
    have hbR : b ∈ y := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.le_of_mem_spec hyB' hb
    have hbE : ((b : K) : E) ∈ B3 := hA2B3 (hle2 (mem_toE hb))
    have hmE : ((f ^ m * b : K) : E) ∈ B'' := hNAB'' (N.piece_le_etaleRing (mem_toE hm))
    have hcast : ((f ^ m * b : K) : E) = (f : E) ^ m * ((b : K) : E) := by simp
    rw [← mul_mem_idealSet_iff_of_not_mem hQ₃ (B3.pow_mem hfB3 m) hbE (pow_not_mem_idealSet_of_isPrime hQ₃ hfB3 hfQ₃ m), ← hcast,
      htr3 _ hmE, htrN _ hm, InvariantIdeals.pow_mul_mem_nonUnits_iff hfU hbR m]
  have hBB3 : B ≤ B3 := hBB''.trans (hB''B1.trans hB1B3)

  have hB3away : Stages.awayE B3 (f : E) = B3 :=
    le_antisymm (Stages.CentreLocus.awayE_le_of_inv_mem le_rfl (hB1B3 (Stages.inv_mem_awayE_self B'' _)))
      (Stages.subalgebra_le_awayE B3 _)
  have hEt4 : Stages.IsEtaleOverAt B'' B3 (Stages.idealSet Q₃) := by
    refine ⟨hB''B1.trans hB1B3, (f : E), hfB3, hfQ₃, ?_⟩
    rw [hB3away]
    exact Stages.CentreLocus.isEtaleOver_trans (Stages.isEtaleOver_awayE B'' _ hfB'' hf0E) hEt3
  have htr3' : Stages.idealSet Q₃ ∩ (B'' : Set E) = Stages.idealSet Q'' := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩; exact (htr3 z h2).1 h1
    · intro h; exact ⟨(htr3 z (mem_subalgebra_of_mem_idealSet Q'' h)).2 h, mem_subalgebra_of_mem_idealSet Q'' h⟩
  refine ⟨N', B3, Q₃, ⟨?_, hQ₃, hBB3, hA2B3, hB3n, ?_, isEtaleOverAt_trans hQ₃ htr3' hEtB hEt4, htrN'⟩, ?_, ?_⟩
  ·
    refine ⟨by rw [hB'ch.2]; exact ⟨hyB, hfU⟩, Q₃.comap (Subalgebra.inclusion hA2B3), Ideal.IsPrime.comap _, ?_⟩
    intro b hb
    rw [Ideal.mem_comap]
    have := htrN' b hb
    rw [mem_idealSet_iff_mem_ideal Q₃ (hA2B3 (hle2 (mem_toE hb)))] at this
    exact this
  · ext z
    constructor
    · rintro ⟨h1, h2⟩
      rw [← htrQ]
      exact ⟨(htr3 z (hBB'' h2)).1 h1, h2⟩
    · rintro h
      rw [← htrQ] at h
      exact ⟨(htr3 z (hBB'' h.2)).2 h.1, h.2⟩
  · exact IntermediateField.adjoin.mono k _ _ (fun z hz =>
      Algebra.subset_adjoin (Or.inl (Stages.subalgebra_le_awayE N.etaleRing _ hz)))
  · exact IntermediateField.subset_adjoin k _ (Algebra.subset_adjoin (Or.inr rfl))

theorem unitRootsInCompatibleNbhd_holds : UnitRootsInCompatibleNbhd K X π := unitRootsInCompatibleNbhd_of_one K X π (unitRootInCompatibleNbhd_holds K X π)

end Foliation.AllRanks.Global.FieldCriterion
