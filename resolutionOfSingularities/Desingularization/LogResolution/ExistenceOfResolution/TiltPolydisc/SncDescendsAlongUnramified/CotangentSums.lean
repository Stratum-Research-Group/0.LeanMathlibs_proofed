import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityAndEtaleConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescendsAlongUnramified.RadicalAndReduced
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescendsAlongUnramified.CotangentSums
section
open IsLocalRing
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescendsAlongUnramified.sum_smul_toCotangent {R : Type u} [CommRing R] [IsLocalRing R] {s : ℕ} (y : Fin s → R)
    (hy : ∀ i, y i ∈ maximalIdeal R) (c : Fin s → R) :
    ∑ i, residue R (c i) • (maximalIdeal R).toCotangent ⟨y i, hy i⟩ =
      (maximalIdeal R).toCotangent ⟨∑ i, c i * y i,
        Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (hy i))⟩ := by
  have hsum : (⟨∑ i, c i * y i, Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (hy i))⟩ :
      maximalIdeal R) = ∑ i, c i • (⟨y i, hy i⟩ : maximalIdeal R) := by
    ext; simp
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact algebraMap_smul (ResidueField R) (c i) _

variable {O O' : Type u} [CommRing O] [CommRing O'] [IsLocalRing O'] [IsNoetherianRing O'] [IsDomain O']
  [Algebra O O'] [Module.Flat O O'] [Algebra.FormallyUnramified O O'] [Algebra.EssFiniteType O O']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescendsAlongUnramified.map_comap_span_singleton_eq {s : ℕ} (x' : Fin s → O') (α' : Fin s → ℕ) (π₀ : O)
    (hxm : ∀ l, x' l ∈ maximalIdeal O') (hprime : ∀ l, (Ideal.span {x' l}).IsPrime)
    (hne : algebraMap O O' π₀ ≠ 0)
    (hπ : Ideal.span {algebraMap O O' π₀} = Ideal.span {∏ l, x' l ^ α' l}) (hα : ∀ l, 1 ≤ α' l)
    (hdist : ∀ l l', (Ideal.span {x' l}).comap (algebraMap O O') =
      (Ideal.span {x' l'}).comap (algebraMap O O') → l = l')
    (l : Fin s) :
    ((Ideal.span {x' l}).comap (algebraMap O O')).map (algebraMap O O') = Ideal.span {x' l} := by
  have hπpp : ∀ k, π₀ ∈ (Ideal.span {x' k}).comap (algebraMap O O') := by
    intro k
    show algebraMap O O' π₀ ∈ Ideal.span {x' k}
    have h1 : algebraMap O O' π₀ ∈ Ideal.span {∏ l, x' l ^ α' l} := hπ ▸ Ideal.mem_span_singleton_self _
    refine (Ideal.span_singleton_le_span_singleton.mpr ?_) h1
    exact (dvd_pow_self (x' k) (by have := hα k; omega)).trans
      (Finset.dvd_prod_of_mem (fun l => x' l ^ α' l) (Finset.mem_univ k))
  have hP : ∀ k, ((Ideal.span {x' k}).comap (algebraMap O O')).IsPrime := by
    intro k; have := hprime k; infer_instance
  have := hprime l
  have := hP l
  apply le_antisymm Ideal.map_comap_le
  have hrad := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescendsAlongUnramified.isRadical_map_of_isPrime (O' := O') ((Ideal.span {x' l}).comap (algebraMap O O'))
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← hrad.radical, Ideal.radical_eq_sInf,
    Ideal.mem_sInf]
  rintro P ⟨hIP, hPp⟩
  obtain ⟨P1, hP1, hP1P⟩ := Ideal.exists_minimalPrimes_le hIP
  refine hP1P ?_
  have hP1p : P1.IsPrime := hP1.1.1
  have hmapP1 := hP1.1.2
  have hle : (Ideal.span {x' l}).comap (algebraMap O O') ≤ P1.comap (algebraMap O O') :=
    Ideal.map_le_iff_le_comap.mp hmapP1
  have : P1.LiesOver (P1.comap (algebraMap O O')) := ⟨rfl⟩
  obtain ⟨P2, hP2le, hP2p, hP2o⟩ := Ideal.exists_ideal_le_liesOver_of_le
    (p := (Ideal.span {x' l}).comap (algebraMap O O')) P1 hle
  have hP2map : ((Ideal.span {x' l}).comap (algebraMap O O')).map (algebraMap O O') ≤ P2 :=
    Ideal.map_le_iff_le_comap.mpr (le_of_eq hP2o.over)
  have hP12 : P1 = P2 := le_antisymm (hP1.2 ⟨hP2p, hP2map⟩ hP2le) hP2le
  have hover : P1.comap (algebraMap O O') = (Ideal.span {x' l}).comap (algebraMap O O') := by
    rw [hP12]; exact hP2o.over.symm
  have hprodP1 : ∏ k, x' k ^ α' k ∈ P1 := by
    have h2 : ∏ k, x' k ^ α' k ∈ Ideal.span {algebraMap O O' π₀} := hπ ▸ Ideal.mem_span_singleton_self _
    refine (Ideal.span_le.mpr ?_) h2
    rw [Set.singleton_subset_iff]
    exact hmapP1 (Ideal.mem_map_of_mem _ (hπpp l))
  obtain ⟨k, -, hk⟩ := (Ideal.IsPrime.prod_mem_iff (p := P1)).mp hprodP1
  have hkP1 : x' k ∈ P1 := hP1p.mem_of_pow_mem _ hk
  have hkl : (Ideal.span {x' k}).comap (algebraMap O O') ≤ (Ideal.span {x' l}).comap (algebraMap O O') :=
    hover ▸ Ideal.comap_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hkP1))
  have heq : (Ideal.span {x' k}).comap (algebraMap O O') = (Ideal.span {x' l}).comap (algebraMap O O') := by
    by_contra hne'
    have := hP k
    have : (Ideal.span {x' l}).LiesOver ((Ideal.span {x' l}).comap (algebraMap O O')) := ⟨rfl⟩
    obtain ⟨P3, hP3lt, hP3p, hP3o⟩ := Ideal.exists_ideal_lt_liesOver_of_lt
      (p := (Ideal.span {x' k}).comap (algebraMap O O')) (Ideal.span {x' l}) (lt_of_le_of_ne hkl hne')
    have hbot := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescendsAlongUnramified.eq_bot_of_lt_span_singleton (hxm l) P3 hP3lt
    apply hne
    have h3 : π₀ ∈ P3.under O := hP3o.over ▸ hπpp k
    have h4 : algebraMap O O' π₀ ∈ P3 := h3
    rw [hbot] at h4
    simpa using h4
  rw [← hdist k l heq]
  exact hkP1

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescendsAlongUnramified.CotangentSums
