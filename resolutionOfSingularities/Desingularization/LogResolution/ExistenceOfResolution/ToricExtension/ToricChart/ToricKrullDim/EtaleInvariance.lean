import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.EtaleInvariance
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.map_comap_eq_maximalIdeal_of_etale (P S : Type u) [CommRing P] [CommRing S] [Algebra P S] [Algebra.Etale P S]
    (z : Ideal S) [z.IsPrime] :
    (z.comap (algebraMap P S)).map (algebraMap P (Localization.AtPrime z)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime z) := by
  set w := z.comap (algebraMap P S) with hw
  have : z.LiesOver w := ⟨rfl⟩
  let _ := Localization.AtPrime.algebraOfLiesOver w z
  exact ((Algebra.isUnramifiedAt_iff_map_eq P w z).1 inferInstance).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.height_eq_height_comap_of_etale (P S : Type u) [CommRing P] [CommRing S] [Algebra P S] [Algebra.Etale P S]
    [IsNoetherianRing P] [IsNoetherianRing S] (z : Ideal S) [z.IsPrime] :
    z.height = (z.comap (algebraMap P S)).height := by
  set w := z.comap (algebraMap P S) with hw
  have : z.LiesOver w := ⟨rfl⟩
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown w z]
  suffices h : (z.map (Ideal.Quotient.mk (w.map (algebraMap P S)))).height = 0 by rw [h, add_zero]
  have hU := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.map_comap_eq_maximalIdeal_of_etale P S z
  have hle : w.map (algebraMap P S) ≤ z := Ideal.map_le_iff_le_comap.2 le_rfl
  have hzq : (z.map (Ideal.Quotient.mk (w.map (algebraMap P S)))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  rw [Ideal.height_eq_zero_iff]
  set J := w.map (algebraMap P S)
  refine ⟨⟨hzq, bot_le⟩, fun q hq hqz => ?_⟩
  have := hq.1
  have hq' : (q.comap (Ideal.Quotient.mk J)).IsPrime := Ideal.comap_isPrime _ _
  have hJq : J ≤ q.comap (Ideal.Quotient.mk J) := fun x hx => by
    simp [Ideal.Quotient.eq_zero_iff_mem.2 hx]
  have hq'z : q.comap (Ideal.Quotient.mk J) ≤ z := by
    intro x hx
    have hm : Ideal.Quotient.mk J x ∈ z.map (Ideal.Quotient.mk J) := hqz hx
    obtain ⟨y, hy, hxy⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hm
    have h3 : y - x ∈ J := Ideal.Quotient.eq.1 hxy
    have h4 := z.sub_mem hy (hle h3)
    simpa using h4
  have hzq' : z ≤ q.comap (Ideal.Quotient.mk J) := by
    intro x hx
    have h1 : algebraMap S (Localization.AtPrime z) x ∈ IsLocalRing.maximalIdeal _ := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ hx
    rw [← hU, IsScalarTower.algebraMap_eq P S (Localization.AtPrime z), ← Ideal.map_map] at h1
    have h2 := Ideal.map_mono (f := algebraMap S (Localization.AtPrime z)) hJq h1
    have hdis : Disjoint (z.primeCompl : Set S) (q.comap (Ideal.Quotient.mk J) : Set S) := by
      rw [Set.disjoint_left]
      intro a ha hb
      exact ha (hq'z hb)
    have h5 := IsLocalization.under_map_of_isPrime_disjoint z.primeCompl
      (Localization.AtPrime z) (I := q.comap (Ideal.Quotient.mk J)) hq' hdis
    rw [Ideal.under_def] at h5
    rwa [← Ideal.mem_comap, h5] at h2
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
  exact hzq' hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isRegularLocalRing_localization_of_etale (P S : Type u) [CommRing P] [CommRing S] [Algebra P S] [Algebra.Etale P S]
    [IsNoetherianRing P] [IsNoetherianRing S] (z : Ideal S) [z.IsPrime]
    (h : IsRegularLocalRing (Localization.AtPrime (z.comap (algebraMap P S)))) :
    IsRegularLocalRing (Localization.AtPrime z) := by
  set w := z.comap (algebraMap P S) with hw
  have hz : z.LiesOver w := ⟨rfl⟩
  let f := Localization.localRingHom w z (algebraMap P S) rfl
  have hmax : (IsLocalRing.maximalIdeal (Localization.AtPrime w)).map f =
      IsLocalRing.maximalIdeal (Localization.AtPrime z) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.map_comap_eq_maximalIdeal_of_etale P S z, ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]
    congr 1
    ext x
    simp [f, Localization.localRingHom_to_map, ← IsScalarTower.algebraMap_apply]
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height z (Localization.AtPrime z), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.height_eq_height_comap_of_etale P S z,
    ← IsLocalization.AtPrime.ringKrullDim_eq_height w (Localization.AtPrime w), ← hmax,
    ← IsRegularLocalRing.spanFinrank_maximalIdeal]
  exact_mod_cast Ideal.spanFinrank_map_le_of_fg f (IsNoetherian.noetherian _)

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.EtaleInvariance
