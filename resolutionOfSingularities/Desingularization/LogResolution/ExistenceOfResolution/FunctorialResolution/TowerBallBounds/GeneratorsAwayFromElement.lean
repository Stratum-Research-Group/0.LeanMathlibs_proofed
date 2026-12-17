import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.ChartConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.GeneratorsAwayFromElement
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.exists_mem_generator_of_localization_away {T B : Type*} [CommRing T] [CommRing B] [Algebra T B] (r : T) [IsLocalization.Away r B]
    (I : Ideal T) (f' : B) (hf' : f' ∈ nonZeroDivisors B) (hI : I.map (algebraMap T B) = Ideal.span {f'})
    (𝔮 : Ideal T) [h𝔮 : 𝔮.IsPrime] (hr : r ∉ 𝔮) :
    ∃ g ∈ I, ∀ y : T, algebraMap T B y ∈ Ideal.span {f'} → ∃ c ∉ 𝔮, ∃ a, c * y = g * a := by
  have hpow : ∀ t ∈ Submonoid.powers r, t ∉ 𝔮 := by
    rintro t ⟨k, rfl⟩ ht
    exact hr (h𝔮.mem_of_pow_mem k ht)
  have hdisj : Disjoint (Submonoid.powers r : Set T) 𝔮 :=
    Set.disjoint_left.mpr fun t ht ht' => hpow t ht ht'
  have hQ : (𝔮.map (algebraMap T B)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers r) B 𝔮 h𝔮 hdisj
  have hmem : f' ∈ Ideal.span (algebraMap T B '' I) := by
    rw [← Ideal.map, hI]
    exact Ideal.mem_span_singleton_self f'
  obtain ⟨cf, hsupp, hsum⟩ := Submodule.mem_span_set.mp hmem
  have hd : ∀ m ∈ cf.support, ∃ d : B, m = d * f' := by
    intro m hm
    have hm2 : m ∈ Ideal.span {f'} := by
      rw [← hI]
      exact Ideal.subset_span (hsupp hm)
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hm2
    exact ⟨d, hd.symm⟩
  choose! d hdm using hd
  have hone : (cf.sum fun m c => c * d m) = 1 := by
    have e : (cf.sum fun m c => c * d m) * f' = 1 * f' := by
      rw [one_mul, Finsupp.sum, Finset.sum_mul]
      conv_rhs => rw [← hsum, Finsupp.sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := hdm m hm
      calc cf m * d m * f' = cf m * (d m * f') := by ring
        _ = cf m • m := by rw [smul_eq_mul, ← hm']
    have h0 : ((cf.sum fun m c => c * d m) - 1) * f' = 0 := by rw [sub_mul, e, sub_self]
    exact sub_eq_zero.mp (mem_nonZeroDivisors_iff_right.mp hf' _ h0)
  have hex : ∃ m ∈ cf.support, cf m * d m ∉ 𝔮.map (algebraMap T B) := by
    by_contra hcon
    push Not at hcon
    have hs : (cf.sum fun m c => c * d m) ∈ 𝔮.map (algebraMap T B) :=
      Ideal.sum_mem _ fun m hm => hcon m hm
    rw [hone] at hs
    exact hQ.ne_top ((Ideal.eq_top_iff_one _).mpr hs)
  obtain ⟨m, hm, hmQ⟩ := hex
  have hdQ : d m ∉ 𝔮.map (algebraMap T B) := fun h => hmQ (Ideal.mul_mem_left _ _ h)
  obtain ⟨g, hgI, hgm⟩ := hsupp hm
  refine ⟨g, hgI, fun y hy => ?_⟩
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hy
  obtain ⟨⟨δ, s⟩, hδ⟩ := IsLocalization.mk'_surjective (Submonoid.powers r) (d m)
  obtain ⟨⟨ε, s'⟩, hε⟩ := IsLocalization.mk'_surjective (Submonoid.powers r) e
  have h1 : d m * algebraMap T B y = e * algebraMap T B g := by
    have hm' := hdm m hm
    rw [← he, hgm]
    calc d m * (e * f') = e * (d m * f') := by ring
      _ = e * m := by rw [← hm']
  have key : algebraMap T B (δ * y * s') = algebraMap T B (ε * g * s) := by
    rw [map_mul, map_mul, map_mul, map_mul, ← IsLocalization.mk'_spec B δ s,
      ← IsLocalization.mk'_spec B ε s']
    simp only at hδ hε
    rw [hδ, hε]
    linear_combination (algebraMap T B s * algebraMap T B s') * h1
  obtain ⟨⟨t, ht⟩, htt⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers r) B).mp key
  have hδ𝔮 : δ ∉ 𝔮 := by
    intro h
    apply hdQ
    simp only at hδ
    rw [← hδ, IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ h)
  refine ⟨t * δ * s', ?_, t * ε * s, by simp only at htt; linear_combination htt⟩
  intro hc
  rcases h𝔮.mem_or_mem hc with hc | hc
  · rcases h𝔮.mem_or_mem hc with hc | hc
    · exact hpow t ht hc
    · exact hδ𝔮 hc
  · exact hpow _ s'.2 hc

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.GeneratorsAwayFromElement
