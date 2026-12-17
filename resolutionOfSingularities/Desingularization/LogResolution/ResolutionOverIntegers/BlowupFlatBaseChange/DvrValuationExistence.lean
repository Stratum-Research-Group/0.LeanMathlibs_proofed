import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.DvrOfSubringValuation

namespace Desingularization.LogResolution.ExistenceOfResolution.IntegralOverIdealValuation

variable {K : Type*} [Field K]

theorem valuation_lt_one_of_ofPrime_le (A : Subring K) (P : Ideal A) [P.IsPrime] (V : ValuationSubring K)
    (hV : LocalSubring.ofPrime A P ≤ V.toLocalSubring) (a : A) (ha : a ∈ P) :
    V.valuation (a : K) < 1 := by
  obtain ⟨h, hloc⟩ := LocalSubring.le_def.mp hV
  have hc : algebraMap A (LocalSubring.ofPrime A P).toSubring a ∈
      IsLocalRing.maximalIdeal (LocalSubring.ofPrime A P).toSubring :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P a).mpr ha
  rcases V.valuation_lt_one_or_eq_one ⟨(a : K), h (LocalSubring.le_ofPrime A P a.2)⟩ with h1 | h1
  · exact h1
  · exfalso
    have hu : IsUnit (Subring.inclusion h (algebraMap A (LocalSubring.ofPrime A P).toSubring a)) :=
      (V.valuation_eq_one_iff _).mpr h1
    exact hc (isUnit_of_map_unit (Subring.inclusion h) _ hu)

theorem isMaximal_ofPrime_of_height_le_one (A : Subring K) (P : Ideal A) [P.IsPrime] (hP : P.height ≤ 1)
    (q : Ideal (LocalSubring.ofPrime A P).toSubring) (hq : q.IsPrime) (hq0 : q ≠ ⊥) :
    q.IsMaximal := by
  have hle : q.comap (algebraMap A (LocalSubring.ofPrime A P).toSubring) ≤ P := fun a ha =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P a).mp
      (IsLocalRing.le_maximalIdeal hq.ne_top ha)
  have hmc : Ideal.map (algebraMap A (LocalSubring.ofPrime A P).toSubring)
      (q.comap (algebraMap A (LocalSubring.ofPrime A P).toSubring)) = q :=
    IsLocalization.map_under P.primeCompl _ q
  have hq' : (q.comap (algebraMap A (LocalSubring.ofPrime A P).toSubring)).IsPrime :=
    Ideal.comap_isPrime _ q
  have hne : q.comap (algebraMap A (LocalSubring.ofPrime A P).toSubring) ≠ ⊥ := by
    intro h
    apply hq0
    rw [← hmc, h, Ideal.map_bot]
  have heq : q.comap (algebraMap A (LocalSubring.ofPrime A P).toSubring) = P := by
    by_contra hne'
    have hlt := lt_of_le_of_ne hle hne'
    have h1 := (Ideal.height_le_iff (n := 1)).mp (by simpa using hP) _ hq' hlt
    have h0 : (q.comap (algebraMap A (LocalSubring.ofPrime A P).toSubring)).height = 0 :=
      Order.lt_one_iff.mp (by simpa using h1)
    exact hne (Ideal.height_eq_zero_iff_eq_bot.mp h0)
  rw [← hmc, heq, IsLocalization.AtPrime.map_eq_maximalIdeal P _]
  exact IsLocalRing.maximalIdeal.isMaximal _

theorem exists_dvr_valuation_lt_one_of_ne_bot_ne_top (S : Subring K) [IsNoetherianRing S]
    (hfrac : ∀ z : K, ∃ a b : S, b ≠ 0 ∧ z * b = a) (𝔞 : Ideal S) (h0 : 𝔞 ≠ ⊥) (h1 : 𝔞 ≠ ⊤) :
    ∃ V : ValuationSubring K, IsDiscreteValuationRing V ∧ (∀ s : S, (s : K) ∈ V) ∧
      ∀ a ∈ 𝔞, V.valuation (a : K) < 1 := by
  classical
  obtain ⟨Q, hQ, h𝔞Q⟩ := Ideal.exists_le_maximal 𝔞 h1
  obtain ⟨W, hW⟩ := (LocalSubring.ofPrime S Q).exists_le_valuationSubring
  have hSW : ∀ s : S, (s : K) ∈ W := fun s =>
    (LocalSubring.le_def.mp hW).1 (LocalSubring.le_ofPrime S Q s.2)
  have hQW : ∀ a ∈ Q, W.valuation (a : K) < 1 := fun a ha =>
    valuation_lt_one_of_ofPrime_le S Q W hW a ha
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian 𝔞 : 𝔞.FG)
  have hGne : G.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    apply h0
    rw [← hG]
    simp
  obtain ⟨g, hgG, hgmax⟩ := G.exists_max_image (fun a => W.valuation (a : K)) hGne
  have hg𝔞 : g ∈ 𝔞 := hG ▸ Submodule.subset_span hgG
  have hg0 : (g : K) ≠ 0 := by
    intro hg
    apply h0
    rw [← hG, Submodule.span_eq_bot]
    intro a ha
    have h2 := hgmax a ha
    rw [hg, map_zero] at h2
    have h3 : W.valuation (a : K) = 0 := le_antisymm h2 zero_le
    exact Subtype.ext (by simpa using h3)
  have hvg : 0 < W.valuation (g : K) := by rw [zero_lt_iff, Valuation.ne_zero_iff]; exact hg0
  let S' : Subalgebra S K := Algebra.adjoin S (↑(G.image fun a : S => (a : K) / g) : Set K)
  have hft : Algebra.FiniteType S S' :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset _)
  have hnoeth : IsNoetherianRing S' := Algebra.FiniteType.isNoetherianRing S S'
  let T : Subring K := S'.toSubring
  have hTn : IsNoetherianRing T := hnoeth
  have hST : ∀ s : S, (s : K) ∈ T := fun s => S'.algebraMap_mem s
  have hgen : ∀ a ∈ G, (a : K) / g ∈ T := fun a ha =>
    Algebra.subset_adjoin (by simp only [Finset.coe_image]; exact ⟨a, ha, rfl⟩)
  have hTW : ∀ t ∈ T, t ∈ W := by
    intro t ht
    change t ∈ S' at ht
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      rw [← W.valuation_le_one_iff, map_div₀, div_le_one₀ hvg]
      exact hgmax a ha
    | algebraMap s => exact hSW s
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have hginv : (g : K)⁻¹ ∉ T := by
    intro h
    have h2 := (W.valuation_le_one_iff _).mpr (hTW _ h)
    have h3 := hQW g (h𝔞Q hg𝔞)
    rw [map_inv₀, inv_le_one₀ hvg] at h2
    exact absurd h3 (not_lt.mpr h2)
  let y : T := ⟨g, hST g⟩
  have hyu : ¬ IsUnit y := by
    intro hu
    obtain ⟨z, hz⟩ := hu.exists_right_inv
    apply hginv
    have hz' : (g : K) * z = 1 := congrArg Subtype.val hz
    rw [← eq_inv_of_mul_eq_one_right hz']
    exact z.2
  have hspan : Ideal.span {y} ≠ ⊤ := by
    rwa [Ne, Ideal.span_singleton_eq_top]
  obtain ⟨M, hM, hyM⟩ := Ideal.exists_le_maximal _ hspan
  obtain ⟨P, hP, -⟩ := Ideal.exists_minimalPrimes_le hyM
  have hPp : P.IsPrime := hP.1.1
  have hPh : P.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP
  have hyP : y ∈ P := hP.1.2 (Ideal.mem_span_singleton_self y)
  have hCn : IsNoetherianRing (LocalSubring.ofPrime T P).toSubring :=
    IsLocalization.isNoetherianRing P.primeCompl _ hTn
  have hTC : ∀ t : T, (t : K) ∈ (LocalSubring.ofPrime T P).toSubring := fun t =>
    LocalSubring.le_ofPrime T P t.2
  have hfracC : ∀ z : K, ∃ a b : (LocalSubring.ofPrime T P).toSubring, b ≠ 0 ∧ z * b = a := by
    intro z
    obtain ⟨a, b, hb, hab⟩ := hfrac z
    refine ⟨⟨a, hTC ⟨a, hST a⟩⟩, ⟨b, hTC ⟨b, hST b⟩⟩, ?_, hab⟩
    intro h
    exact hb (Subtype.ext (by simpa using congrArg Subtype.val h))
  obtain ⟨V, hV⟩ := (LocalSubring.ofPrime T P).exists_le_valuationSubring
  have hCV : ∀ c : (LocalSubring.ofPrime T P).toSubring, (c : K) ∈ V := fun c =>
    (LocalSubring.le_def.mp hV).1 c.2
  have hyV : V.valuation (g : K) < 1 := valuation_lt_one_of_ofPrime_le T P V hV y hyP
  have hdvr := isDiscreteValuationRing_of_subring_le (isMaximal_ofPrime_of_height_le_one T P hPh) hfracC V hCV ⟨g, hg0, hyV⟩
  have hSV : ∀ s : S, (s : K) ∈ V := fun s => hCV ⟨s, hTC ⟨s, hST s⟩⟩
  refine ⟨V, hdvr, hSV, ?_⟩
  have hle : ∀ a ∈ 𝔞, V.valuation (a : K) ≤ V.valuation (g : K) := by
    intro a ha
    rw [← hG] at ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      have hxg : (x : K) = ((x : K) / g) * g := (div_mul_cancel₀ _ hg0).symm
      rw [hxg, map_mul]
      calc V.valuation ((x : K) / g) * V.valuation (g : K) ≤ 1 * V.valuation (g : K) :=
            mul_le_mul' ((V.valuation_le_one_iff _).mpr (hCV ⟨_, hTC ⟨_, hgen x hx⟩⟩)) le_rfl
        _ = V.valuation (g : K) := one_mul _
    | zero => simp
    | add x y _ _ hx hy => simpa using V.valuation.map_add_le hx hy
    | smul s x _ hx =>
      rw [smul_eq_mul, Subring.coe_mul, map_mul]
      calc V.valuation (s : K) * V.valuation (x : K) ≤ 1 * V.valuation (g : K) :=
            mul_le_mul' ((V.valuation_le_one_iff _).mpr (hSV s)) hx
        _ = V.valuation (g : K) := one_mul _
  exact fun a ha => lt_of_le_of_lt (hle a ha) hyV

end Desingularization.LogResolution.ExistenceOfResolution.IntegralOverIdealValuation
