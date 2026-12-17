import Desingularization.KummerCovers.KummerChartData
import Desingularization.KummerCovers.GcdCoprimeFactorization
import Desingularization.KummerCovers.TranscendenceBasisLift

open MvPolynomial IsLocalRing

universe u

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

variable {O : Type u} [CommRing O]

theorem prod_zpow_eq_zpow_sum {G : Type*} [CommGroup G] (g : G) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, g ^ f i = g ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

theorem exists_chartData_of_monomial_uniformizer [IsDomain O] [IsDiscreteValuationRing O] (hchar : ∀ n : ℕ, n ≠ 0 → IsUnit (n : O))
    {ϖ : O} (hϖ : Irreducible ϖ) {m : ℕ}
    {ChartRing S : Type u} [CommRing ChartRing] [Algebra O ChartRing] [Algebra.FiniteType O ChartRing] [CommRing S] [IsLocalRing S]
    [Algebra ChartRing S]
    (𝔭0 : Ideal ChartRing) [𝔭0.IsPrime] [IsLocalization.AtPrime S 𝔭0]
    (n : ℕ) (xs : Fin n → S) (a : Fin n → ℕ) (es : Sˣ)
    (hreg : Ideal.span (Set.range xs) = maximalIdeal S) (hn : (n : WithBot ℕ∞) = ringKrullDim S)
    (ha : ∀ i, a i = 0 ∨ a i ∣ m) (hmono : algebraMap ChartRing S (algebraMap O ChartRing ϖ) = es * ∏ i, xs i ^ a i)
    (h𝔪 : algebraMap O ChartRing ϖ ∈ 𝔭0) :
    ∃ h ∉ 𝔭0, ∀ (B : Type u) [CommRing B] [Algebra ChartRing B] [IsLocalization.Away h B] [Algebra O B]
      [IsScalarTower O ChartRing B] [Algebra B S] [IsScalarTower ChartRing B S] (𝔭B : Ideal B) [𝔭B.IsPrime]
      [IsLocalization.AtPrime S 𝔭B],
      ∃ g ∉ 𝔭B, ∀ (B' : Type u) [CommRing B'] [Algebra B B'] [IsLocalization.Away g B'] [Algebra O B']
        [IsScalarTower O B B'],
        ∃ (r s d : ℕ) (a' : Fin r → ℕ) (u : B'ˣ) (x : Fin r → B') (y : Fin s → B') (v : Fin r → (KummerCover d u)ˣ),
          ChartData (algebraMap O B') ϖ m a' u x y v := by
  classical

  have hxs : ∀ i, ∃ b s : ChartRing, s ∉ 𝔭0 ∧ xs i * algebraMap ChartRing S s = algebraMap ChartRing S b := fun i => by
    obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.mk'_surjective 𝔭0.primeCompl (xs i)
    exact ⟨b, s, s.2, by rw [← hbs, IsLocalization.mk'_spec]⟩
  choose b s hs hbs using hxs
  obtain ⟨⟨c0, s0⟩, hes⟩ := IsLocalization.mk'_surjective 𝔭0.primeCompl (es : S)
  have hc0 : c0 ∉ 𝔭0 := fun hc => by
    have h1 : algebraMap ChartRing S c0 ∈ maximalIdeal S := (IsLocalization.AtPrime.to_map_mem_maximal_iff S 𝔭0 c0).2 hc
    have h2 : algebraMap ChartRing S c0 = es * algebraMap ChartRing S s0 := by rw [← hes, IsLocalization.mk'_spec]
    rw [h2] at h1
    exact (maximalIdeal.isMaximal S).ne_top (Ideal.eq_top_of_isUnit_mem _ h1
      (es.isUnit.mul (IsLocalization.map_units S s0)))
  have hes' : es * algebraMap ChartRing S s0 = algebraMap ChartRing S c0 := by rw [← hes, IsLocalization.mk'_spec]

  set Sden : ChartRing := s0 * ∏ i, s i ^ a i with hSden
  set Pb : ChartRing := ∏ i, b i ^ a i with hPb
  have hrelS : algebraMap ChartRing S (Sden * algebraMap O ChartRing ϖ) = algebraMap ChartRing S (c0 * Pb) := by
    simp only [hSden, hPb, map_mul, map_prod, map_pow, hmono]
    rw [← hes']
    simp only [← hbs, mul_pow, Finset.prod_mul_distrib]
    ring
  obtain ⟨⟨h1, hh1⟩, hh1eq⟩ := IsLocalization.exists_of_eq (M := 𝔭0.primeCompl) hrelS
  have hsprod : (∏ i, s i) ∈ 𝔭0.primeCompl := prod_mem fun i _ => hs i
  refine ⟨h1 * s0 * (∏ i, s i) * c0,
    𝔭0.primeCompl.mul_mem (𝔭0.primeCompl.mul_mem (𝔭0.primeCompl.mul_mem hh1 s0.2) hsprod) hc0,
    fun B _ _ _ _ _ _ _ 𝔭B _ _ => ?_⟩
  have hhu : IsUnit (algebraMap ChartRing B (h1 * s0 * (∏ i, s i) * c0)) := IsLocalization.Away.algebraMap_isUnit _
  have hu_h1 : IsUnit (algebraMap ChartRing B h1) := isUnit_of_dvd_unit (map_dvd _ ⟨s0 * (∏ i, s i) * c0, by ring⟩) hhu
  have hu_s0 : IsUnit (algebraMap ChartRing B s0) := isUnit_of_dvd_unit (map_dvd _ ⟨h1 * (∏ i, s i) * c0, by ring⟩) hhu
  have hu_c0 : IsUnit (algebraMap ChartRing B c0) := isUnit_of_dvd_unit (map_dvd _ ⟨h1 * s0 * (∏ i, s i), by ring⟩) hhu
  have hu_s : ∀ i, IsUnit (algebraMap ChartRing B (s i)) := fun i => isUnit_of_dvd_unit
    (map_dvd _ ((Finset.dvd_prod_of_mem s (Finset.mem_univ i)).trans ⟨h1 * s0 * c0, by ring⟩)) hhu
  have hu_den : IsUnit (algebraMap ChartRing B Sden) := by
    rw [hSden, map_mul, map_prod]
    exact hu_s0.mul (Finset.prod_induction _ IsUnit (fun _ _ h h' => h.mul h') isUnit_one
      (fun i _ => by rw [map_pow]; exact (hu_s i).pow _))
  let uB : Bˣ := hu_c0.unit * hu_den.unit⁻¹
  have hrelB : algebraMap O B ϖ = (uB : B) * algebraMap ChartRing B Pb := by
    have h2 := congrArg (algebraMap ChartRing B) hh1eq
    simp only [map_mul] at h2
    have h3 := hu_h1.mul_left_cancel h2
    rw [IsScalarTower.algebraMap_apply O ChartRing B]
    refine (Units.mul_right_inj hu_den.unit).1 ?_
    rw [IsUnit.unit_spec, h3, Units.val_mul, IsUnit.unit_spec]
    rw [show algebraMap ChartRing B c0 * ↑hu_den.unit⁻¹ * algebraMap ChartRing B Pb =
      ↑hu_den.unit⁻¹ * (algebraMap ChartRing B c0 * algebraMap ChartRing B Pb) by ring]
    rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

  let Ip := {i : Fin n // 0 < a i}
  let I0 := {i : Fin n // ¬ 0 < a i}
  have hcardle : Fintype.card Ip ≤ n := by simpa using Fintype.card_subtype_le (fun i : Fin n => 0 < a i)
  have hcardc : Fintype.card I0 = n - Fintype.card Ip := by
    have := Fintype.card_subtype_compl (fun i : Fin n => 0 < a i)
    rw [Fintype.card_fin] at this
    exact this
  have hn_rt : Fintype.card Ip + Fintype.card I0 = n := by omega
  let eP : Fin (Fintype.card Ip) ≃ Ip := (Fintype.equivFin Ip).symm
  let e0 : Fin (Fintype.card I0) ≃ I0 := (Fintype.equivFin I0).symm
  have hPb : Pb = ∏ j, b (eP j) ^ a (eP j) := by
    rw [hPb, ← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin n => 0 < a i)]
    have h1 : ∏ i : I0, b i ^ a i = 1 :=
      Finset.prod_eq_one fun i _ => by rw [Nat.eq_zero_of_not_pos i.2, pow_zero]
    rw [h1, mul_one]
    exact (Equiv.prod_comp eP (fun i : Ip => b i ^ a i)).symm
  have hr : 0 < Fintype.card Ip := by
    by_contra h0
    have hall : ∀ i, a i = 0 := fun i => by
      by_contra hai
      have : Nonempty Ip := ⟨⟨i, Nat.pos_of_ne_zero hai⟩⟩
      exact h0 Fintype.card_pos
    have hϖu : IsUnit (algebraMap ChartRing S (algebraMap O ChartRing ϖ)) := by
      rw [hmono]; simp [hall]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S 𝔭0 _).2 h𝔪 |> fun hm =>
      (maximalIdeal.isMaximal S).ne_top (Ideal.eq_top_of_isUnit_mem _ hm hϖu)
  obtain ⟨d, a', hd, hda, hcop⟩ := exists_gcd_split hr (fun j => a (eP j)) (fun j => (eP j).2)
  have hdiv : ∀ j, d * a' j ∣ m := fun j => by
    rw [← hda j]
    exact (ha (eP j)).resolve_left (eP j).2.ne'
  have ha' : ∀ j, 0 < a' j := fun j => by
    have := (eP j).2
    change 0 < a (eP j) at this
    rw [hda j] at this
    exact Nat.pos_of_mul_pos_left this
  let x : Fin (Fintype.card Ip) → B := fun j => algebraMap ChartRing B (b (eP j))
  let yp : Fin (Fintype.card I0) → B := fun j => algebraMap ChartRing B (b (e0 j))
  have hrel : algebraMap O B ϖ = (uB : B) * ∏ j, x j ^ (d * a' j) := by
    rw [hrelB, hPb, map_prod]
    simp only [map_pow, x, ← hda]
  have hTu := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isUnit_root_kummerCover hd uB
  obtain ⟨c, hc⟩ := hcop
  let v : Fin (Fintype.card Ip) → (KummerCover d uB)ˣ := fun j => hTu.unit ^ (c j)
  have hv : ∏ j, (v j : KummerCover d uB) ^ a' j = AdjoinRoot.root _ := by
    have : ∏ j, (v j) ^ a' j = hTu.unit := by
      simp only [v, ← zpow_natCast, ← zpow_mul]
      rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.prod_zpow_eq_zpow_sum, hc, zpow_one]
    have h2 := congrArg (fun w : (KummerCover d uB)ˣ => (w : KummerCover d uB)) this
    simpa [Units.coe_prod, Units.val_pow_eq_pow_val] using h2

  have hcomapB : 𝔭B.comap (algebraMap ChartRing B) = 𝔭0 := by
    rw [← IsLocalization.AtPrime.under_maximalIdeal S 𝔭B, ← IsLocalization.AtPrime.under_maximalIdeal S 𝔭0,
      Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
  have hspanS : Ideal.span (Set.range fun i => algebraMap ChartRing S (b i)) = maximalIdeal S := by
    rw [← hreg]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      show algebraMap ChartRing S (b i) ∈ Ideal.span (Set.range xs)
      rw [← hbs i]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have hu := IsLocalization.map_units S (⟨s i, hs i⟩ : 𝔭0.primeCompl)
      have : xs i = algebraMap ChartRing S (b i) * ↑hu.unit⁻¹ := by
        rw [← hbs i, mul_assoc, IsUnit.mul_val_inv, mul_one]
      rw [SetLike.mem_coe, this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hrange : Set.range x ∪ Set.range yp = Set.range fun i => algebraMap ChartRing B (b i) := by
    ext y; constructor
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      by_cases hi : 0 < a i
      · exact Or.inl ⟨eP.symm ⟨i, hi⟩, by simp [x]⟩
      · exact Or.inr ⟨e0.symm ⟨i, hi⟩, by simp [yp]⟩
  let L := Localization.AtPrime 𝔭B
  let eL : S ≃ₐ[B] L := IsLocalization.algEquiv 𝔭B.primeCompl S L
  have hmax : Ideal.map (algebraMap B L) (Ideal.span (Set.range x ∪ Set.range yp)) = maximalIdeal L := by
    have h1 : algebraMap B L = (eL.toRingEquiv.toRingHom).comp (algebraMap B S) := by
      ext y; simp
    rw [hrange, h1, ← Ideal.map_map, Ideal.map_span, ← Set.range_comp]
    have h2 : (algebraMap B S ∘ fun i => algebraMap ChartRing B (b i)) = fun i => algebraMap ChartRing S (b i) := by
      funext i; simp [← IsScalarTower.algebraMap_apply]
    rw [h2, hspanS]
    exact IsLocalRing.map_ringEquiv_maximalIdeal eL.toRingEquiv
  have hdim : ((Fintype.card Ip + Fintype.card I0 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim L := by
    rw [hn_rt, hn]; exact (ringKrullDim_eq_of_ringEquiv eL.toRingEquiv).le
  have hϖ' : maximalIdeal O = Ideal.span {ϖ} := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have h𝔪B : maximalIdeal O ≤ 𝔭B.comap (algebraMap O B) := by
    rw [hϖ', Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
      IsScalarTower.algebraMap_apply O ChartRing B, ← Ideal.mem_comap, hcomapB]
    exact h𝔪
  have : Algebra.FinitePresentation ChartRing B := IsLocalization.Away.finitePresentation (h1 * s0 * (∏ i, s i) * c0)
  have : Algebra.FiniteType O B := Algebra.FiniteType.trans (S := ChartRing) inferInstance inferInstance
  obtain ⟨e, z, hind, halg⟩ := exists_transcendence_lift 𝔭B h𝔪B
  obtain ⟨g, hg, H⟩ := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.exists_chartData_localizationAway hr hd a' ha' hdiv ⟨c, hc⟩ hϖ' uB x yp z v hrel hv hchar 𝔭B
    hmax hdim hind halg
  refine ⟨g, hg, fun B' _ _ _ _ _ => ?_⟩
  obtain ⟨u', v', hcd⟩ := H B'
  exact ⟨_, _, d, a', u', _, _, v', hcd⟩

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
