import Foliation.AllRanks.Global.InvariantIdeals.FinerCoverLemmas

universe u

set_option synthInstance.maxHeartbeats 400000
set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification
open Statement.CompleteModels

section Clause1

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

set_option maxHeartbeats 1000000 in

theorem foliationLogDerivationExtensions_mapsTo_finerCover [CharZero k] [IsAlgClosed k] [IsAlgClosed E] (K : IntermediateField k E)
    (hK : Algebra.IsAlgebraic K E) (F : Submodule K (Derivation k K K)) (A A₁ A₂ : Subalgebra k E) (P : Set E)
    (hA : A.FG) (hKA : K ≤ fractionFieldIn A) (hPA : P ⊆ A) (hP0 : ∃ f ∈ P, f ≠ 0) (h₁ : IsAdmissibleCover A A₁ P)
    (h₂ : IsAdmissibleCover A A₂ P) (hfr : fractionFieldIn A₁ ≤ fractionFieldIn A₂) :
    ∀ θ ∈ foliationLogDerivationExtensions K F A₁ P, ∀ x ∈ A₂, θ x ∈ A₂ := by
  classical
  intro θ hθ y hy
  by_contra hnot
  obtain ⟨hFE, hθ1, hθP⟩ := (mem_foliationLogDerivationExtensions_iff K F A₁ P θ).1 hθ
  have hA₁₂ : A₁ ≤ A₂ := le_of_isAdmissibleCover_of_fractionFieldIn_le h₁ h₂ hfr
  have hAA₁ : A ≤ A₁ := isAdmissibleCover_base_le h₁
  have hPA₁ : P ⊆ A₁ := fun x hx => hAA₁ (hPA hx)
  have hPA₂ : P ⊆ A₂ := fun x hx => hA₁₂ (hPA₁ hx)
  obtain ⟨hfg₁, hnorm₁⟩ := admissibleCover_fg_integrallyClosed hA h₁
  obtain ⟨hfg₂, hnorm₂⟩ := admissibleCover_fg_integrallyClosed hA h₂
  have hK1 : K ≤ fractionFieldIn A₁ := le_trans hKA (fractionFieldIn_le_of_le hAA₁)
  have hDP1 : θ ∈ derivationsPreserving (fractionFieldIn A₁) := fun x hx => der_mem_fractionFieldIn A₁ θ hθ1 hx
  have hDP2 : θ ∈ derivationsPreserving (fractionFieldIn A₂) := derivationsPreserving_mono K (fractionFieldIn A₁) (fractionFieldIn A₂) hK hK1 hfr θ hDP1
  have hyF : θ y ∈ fractionFieldIn A₂ := hDP2 y (mem_fractionFieldIn_of_mem A₂ hy)
  obtain ⟨Q, hQ, hQh, ν, hνdiv, hνO, hxQ⟩ := exists_heightOne_divisorial_not_mem' A₂ hfg₂ hnorm₂ hyF hnot
  by_cases hcase : ∃ f, ∃ hf : f ∈ P, (⟨f, hPA₂ hf⟩ : A₂) ∉ Q
  ·
    obtain ⟨f, hfP, hfQ⟩ := hcase
    have hf0 : f ≠ 0 := by
      intro h0
      apply hfQ
      have : (⟨f, hPA₂ hfP⟩ : A₂) = 0 := Subtype.ext h0
      rw [this]; exact Q.zero_mem
    obtain ⟨-, L₁, hL₁, -, -, het₁⟩ := h₁
    obtain ⟨-, L₂, hL₂, -, -, het₂⟩ := h₂
    have het : IsEtaleOver (awayIn A₁ f) (awayIn A₂ f) :=
      isEtaleOver_cancel (het₁ f hfP hf0) (het₂ f hfP hf0) (awayIn_mono hA₁₂ f)
    have hθa := foliationLogDerivationExtensions_subset_awayIn K F A₁ P hfP (hPA₁ hfP) hf0 θ hθ
    have hPaw : P ⊆ awayIn A₁ f := fun x hx => Algebra.subset_adjoin (Or.inl (hPA₁ hx))
    have hθb := foliationLogDerivationExtensions_subset_of_isEtaleOver K F (awayIn A₁ f) (awayIn A₂ f) P hPaw het θ hθa
    obtain ⟨-, hθb2, -⟩ := (mem_foliationLogDerivationExtensions_iff K F (awayIn A₂ f) P θ).1 hθb
    have hyb : y ∈ awayIn A₂ f := Algebra.subset_adjoin (Or.inl hy)
    have hle : awayIn A₂ f ≤ localizationAt A₂ Q := by
      apply Algebra.adjoin_le
      rintro z (hz | hz)
      · exact self_le_localizationAt A₂ Q hz
      · rw [Set.mem_singleton_iff] at hz
        rw [hz]
        exact inv_mem_localizationAt_of_not_mem (⟨f, hPA₂ hfP⟩ : A₂) hfQ
    exact hxQ (hle (hθb2 y hyb))
  ·
    push Not at hcase
    letI iA : Algebra A₁ A₂ := (Subalgebra.inclusion hA₁₂).toRingHom.toAlgebra
    haveI : Algebra.FiniteType k A₁ := (Subalgebra.fg_iff_finiteType A₁).1 hfg₁
    haveI : IsNoetherianRing A₁ := Algebra.FiniteType.isNoetherianRing k A₁
    haveI : Algebra.FiniteType k A₂ := (Subalgebra.fg_iff_finiteType A₂).1 hfg₂
    haveI : IsNoetherianRing A₂ := Algebra.FiniteType.isNoetherianRing k A₂
    haveI hIC1 : IsIntegrallyClosed A₁ := isIntegrallyClosed_of_forall_isIntegral A₁ hnorm₁
    haveI : FaithfulSMul A₁ A₂ := (faithfulSMul_iff_algebraMap_injective A₁ A₂).2
      (fun a b h => Subtype.ext (congrArg Subtype.val h :))
    have hint2 := isIntegral_of_mem_isAdmissibleCover h₂
    haveI : Algebra.IsIntegral A₁ A₂ := by
      constructor
      intro x
      have h1 : IsIntegral A (x : E) := hint2 x x.2
      have h2 : IsIntegral A₁ (x : E) :=
        IsIntegral.map_of_comp_eq (Subalgebra.inclusion hAA₁).toRingHom (RingHom.id E) rfl h1
      let ι : A₂ →ₐ[A₁] E :=
        { toRingHom := (A₂.val : A₂ →+* E)
          commutes' := fun _ => rfl }
      exact (isIntegral_algHom_iff ι (fun u v huv => Subtype.ext huv)).1 h2
    haveI : Q.IsPrime := hQ
    set Q₁ : Ideal A₁ := Q.comap (algebraMap A₁ A₂) with hQ₁def
    haveI hQ₁ : Q₁.IsPrime := Ideal.comap_isPrime _ _
    haveI : Q.LiesOver Q₁ := ⟨rfl⟩
    have hmemQ₁ : ∀ (q : A₁), q ∈ Q₁ ↔ (⟨(q : E), hA₁₂ q.2⟩ : A₂) ∈ Q := fun q => Iff.rfl
    have hh := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown Q₁ Q
    have hle1 : Q₁.height ≤ 1 := by rw [← hQh, hh]; exact le_self_add
    obtain ⟨f, hfP, hf0⟩ := hP0
    have hfQ₁ : (⟨f, hPA₁ hfP⟩ : A₁) ∈ Q₁ := (hmemQ₁ _).2 (hcase f hfP)
    have hne : Q₁ ≠ ⊥ := by
      intro hb
      rw [hb, Ideal.mem_bot] at hfQ₁
      exact hf0 (congrArg Subtype.val hfQ₁)
    have hQ₁h : Q₁.height = 1 :=
      le_antisymm hle1 (Order.one_le_iff_ne_zero.2 (fun h0 => hne (Ideal.height_eq_zero_iff_eq_bot.1 h0)))

    letI : Algebra (fractionFieldIn A₁) (fractionFieldIn A₂) := (IntermediateField.inclusion hfr).toRingHom.toAlgebra
    haveI : IsScalarTower k (fractionFieldIn A₁) (fractionFieldIn A₂) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : FiniteDimensional (fractionFieldIn A₁) (fractionFieldIn A₂) := by
      obtain ⟨A'', ⟨t'', ht''⟩, _, hfr'', -⟩ := hνdiv.2.2
      let ι : fractionFieldIn A₂ →ₐ[fractionFieldIn A₁] E :=
        { toRingHom := ((fractionFieldIn A₂).val : fractionFieldIn A₂ →+* E)
          commutes' := fun _ => rfl }
      have hint : ∀ x ∈ (t'' : Set (fractionFieldIn A₂)), IsIntegral (fractionFieldIn A₁) x := by
        intro x _
        have h1 : IsIntegral (fractionFieldIn A₁) (ι x) := isIntegral_of_le K (fractionFieldIn A₁) hK hK1 (x : E)
        exact (isIntegral_algHom_iff ι (fun u v huv => Subtype.ext huv)).1 h1
      haveI : FiniteDimensional (fractionFieldIn A₁) (IntermediateField.adjoin (fractionFieldIn A₁) (t'' : Set (fractionFieldIn A₂))) :=
        IntermediateField.finiteDimensional_adjoin hint
      have htop : IntermediateField.adjoin (fractionFieldIn A₁) (t'' : Set (fractionFieldIn A₂)) = ⊤ := by
        refine eq_top_iff.2 (fun x _ => ?_)
        obtain ⟨p, hp, q, hq, _, rfl⟩ := hfr'' x
        have hle : A'' ≤ (IntermediateField.adjoin (fractionFieldIn A₁)
            (t'' : Set (fractionFieldIn A₂))).toSubalgebra.restrictScalars k := by
          rw [← ht'', Algebra.adjoin_le_iff]
          intro z hz
          exact IntermediateField.subset_adjoin (fractionFieldIn A₁) _ hz
        exact (IntermediateField.adjoin (fractionFieldIn A₁) (t'' : Set (fractionFieldIn A₂))).div_mem (hle hp) (hle hq)
      rw [htop] at this
      exact (IntermediateField.topEquiv (F := fractionFieldIn A₁) (E := fractionFieldIn A₂)).toLinearEquiv.finiteDimensional
    have hKfg := top_fg_fractionFieldIn' A₁ hfg₁ hnorm₁
    obtain ⟨e, he, ν₀, hdiv₀, hspec⟩ := Curves.GaloisCharts.exists_divisorial_restrict_eq_nsmul hKfg ν hνdiv
    have hspec' : ∀ (w : E) (hw1 : w ∈ fractionFieldIn A₁) (hw2 : w ∈ fractionFieldIn A₂), ν ⟨w, hw2⟩ = e • ν₀ ⟨w, hw1⟩ :=
      fun w hw1 _ => hspec ⟨w, hw1⟩

    have hpos₀ : ∀ q : A₁, q ∈ Q₁ → 0 < ν₀ ⟨(q : E), mem_fractionFieldIn_of_mem A₁ q.2⟩ := by
      intro q hq
      have h1 := pos_of_mem_prime A₂ Q hQ ν hνO ⟨(q : E), hA₁₂ q.2⟩ ((hmemQ₁ q).1 hq)
      rw [hspec' (q : E) (mem_fractionFieldIn_of_mem A₁ q.2)] at h1
      exact (nsmul_pos_iff_withTop he _).1 h1

    have hsup : ∀ w ∈ localizationAt A₁ Q₁, ∃ hw : w ∈ fractionFieldIn A₁, 0 ≤ ν₀ ⟨w, hw⟩ := by
      intro w hw
      obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff_div hQ₁).1 hw
      have hw1 : (a : E) / b ∈ fractionFieldIn A₁ := div_mem (mem_fractionFieldIn_of_mem A₁ a.2) (mem_fractionFieldIn_of_mem A₁ b.2)
      have hbQ : (⟨(b : E), hA₁₂ b.2⟩ : A₂) ∉ Q := fun h => hb ((hmemQ₁ b).2 h)
      have hw2 : (a : E) / b ∈ localizationAt A₂ Q := by
        rw [div_eq_mul_inv]
        exact (localizationAt A₂ Q).mul_mem (self_le_localizationAt A₂ Q (hA₁₂ a.2)) (inv_mem_localizationAt_of_not_mem _ hbQ)
      have hw3 : (a : E) / b ∈ valuationRingIn (fractionFieldIn A₂) ν := by rw [hνO]; exact hw2
      obtain ⟨hw4, hv⟩ := hw3
      refine ⟨hw1, ?_⟩
      rw [hspec' _ hw1 hw4] at hv
      exact (nsmul_nonneg_iff_withTop he _).1 hv

    haveI : IsNoetherianRing A₁.toSubring := inferInstanceAs (IsNoetherianRing A₁)
    haveI : IsIntegrallyClosed A₁.toSubring := inferInstanceAs (IsIntegrallyClosed A₁)
    obtain ⟨t, htQ, ht0, htk⟩ := (Curves.GlobalStep.krullHeightOneDVRIntersection E A₁.toSubring).1 Q₁ hQ₁ hQ₁h
    have ht0' : (t : E) ≠ 0 := fun h => ht0 (Subtype.ext h)
    have hlocIn : ∀ w ∈ Curves.LocalToGlobal.localizationSet A₁.toSubring Q₁, w ∈ localizationAt A₁ Q₁ := by
      rintro w ⟨a, s, hs, hws⟩
      have hs0 : (s : E) ≠ 0 := by
        intro h
        apply hs
        have : s = 0 := Subtype.ext h
        rw [this]; exact Q₁.zero_mem
      rw [mem_localizationAt_iff_div hQ₁]
      refine ⟨a, s, hs, ?_⟩
      have : w * s = a := hws
      field_simp
      exact this
    have hO₀ : valuationRingIn (fractionFieldIn A₁) ν₀ = (localizationAt A₁ Q₁ : Set E) := by
      ext z
      constructor
      · rintro ⟨hz, hv⟩
        by_cases hz0 : z = 0
        · rw [hz0]; exact (localizationAt A₁ Q₁).zero_mem
        have hzfrac : z ∈ Curves.LocalToGlobal.fractionSet A₁.toSubring := by
          obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_div_ne_zero_of_mem_fractionFieldIn z hz
          exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hb0 (congrArg Subtype.val h), by
            show (a : E) / b * b = a
            field_simp⟩
        obtain ⟨m, hm1, hm2⟩ := htk z hzfrac hz0
        rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
        ·
          have hu := hlocIn _ hm1
          have e1 : z = z * (t : E) ^ (-(n : ℤ)) * (t : E) ^ n := by
            rw [zpow_neg, zpow_natCast, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ht0'), mul_one]
          rw [SetLike.mem_coe, e1]
          exact (localizationAt A₁ Q₁).mul_mem hu (pow_mem (self_le_localizationAt A₁ Q₁ t.2) n)
        · by_cases hn : n = 0
          · subst hn
            have hu := hlocIn _ hm1
            simpa using hu
          · exfalso
            have hu := hlocIn _ hm2
            have e2 : (z * (t : E) ^ (-(-(n : ℤ))))⁻¹ = z⁻¹ * ((t : E) ^ n)⁻¹ := by
              rw [neg_neg, zpow_natCast, mul_inv]
            rw [e2] at hu
            obtain ⟨hu1, hu2⟩ := hsup _ hu
            have htn : (show A₁ from t) ^ n ∈ Q₁ := Ideal.pow_mem_of_mem Q₁ htQ n (Nat.pos_of_ne_zero hn)
            have hpos := hpos₀ _ htn
            have htnF : (t : E) ^ n ∈ fractionFieldIn A₁ := pow_mem (mem_fractionFieldIn_of_mem A₁ t.2) n
            have e3 : (⟨(((show A₁ from t) ^ n : A₁) : E), mem_fractionFieldIn_of_mem A₁ ((show A₁ from t) ^ n).2⟩ :
                fractionFieldIn A₁) = ⟨(t : E) ^ n, htnF⟩ := Subtype.ext (by simp)
            rw [e3] at hpos
            set zK : fractionFieldIn A₁ := ⟨z, hz⟩ with hzK
            have hzK0 : zK ≠ 0 := fun h => hz0 (congrArg Subtype.val h)
            have e4 : zK⁻¹ = ⟨z⁻¹ * ((t : E) ^ n)⁻¹, hu1⟩ * ⟨(t : E) ^ n, htnF⟩ := by
              apply Subtype.ext
              show z⁻¹ = z⁻¹ * ((t : E) ^ n)⁻¹ * (t : E) ^ n
              rw [inv_mul_cancel_right₀ (pow_ne_zero _ ht0')]
            have h3 : 0 < ν₀ zK⁻¹ := by
              rw [e4, AddValuation.map_mul]
              exact lt_of_lt_of_le hpos (le_add_of_nonneg_left hu2)
            rw [AddValuation.map_inv] at h3
            obtain ⟨r, hr⟩ := exists_val_eq_coe ν₀ hzK0
            have hv' : 0 ≤ ν₀ zK := hv
            rw [hr] at h3 hv'
            rw [← WithTop.LinearOrderedAddCommGroup.coe_neg] at h3
            have h6 : (0 : ℤ) < -r := by exact_mod_cast h3
            have h7 : (0 : ℤ) ≤ r := by exact_mod_cast hv'
            omega
      · intro hz
        obtain ⟨hw, hv⟩ := hsup z hz
        exact ⟨hw, hv⟩
    have hlam := foliationLogDerivationExtensions_subset_valuationLogDerivations K F A₁ hfg₁ P hPA₁ ⟨f, hfP, hf0⟩ Q₁ hQ₁
      (fun g hg hgP => (hmemQ₁ ⟨g, hg⟩).2 (hcase g hgP)) ν₀ hdiv₀ hO₀ hθ
    have hL := lmu_subset_extension k E K hK F (fractionFieldIn A₁) (fractionFieldIn A₂) hK1 hfr ν₀ ν hdiv₀ hνdiv e he
      (fun x => hspec x) ⟨hFE, hlam⟩
    have hyO : y ∈ valuationRingIn (fractionFieldIn A₂) ν := by rw [hνO]; exact self_le_localizationAt A₂ Q hy
    have h5 := hL.2.2.1 y hyO
    rw [hνO] at h5
    exact hxQ h5

end Clause1

end Foliation.AllRanks.Global.InvariantIdeals
