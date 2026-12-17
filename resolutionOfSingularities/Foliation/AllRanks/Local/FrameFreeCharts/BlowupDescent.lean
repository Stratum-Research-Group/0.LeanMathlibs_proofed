import Foliation.AllRanks.Local.FrameFreeCharts.BlowupDescentStatement
import Foliation.AllRanks.Local.FrameFreeCharts.GaloisStableIdeal
import Foliation.AllRanks.Local.FrameFreeCharts.InvariantIdealDescent
import Foliation.AllRanks.Local.FrameFreeCharts.BlowupChartFractions
import Foliation.Curves.GlobalStep.BlowupGaloisDescent

namespace Foliation.AllRanks.Local.FrameFreeCharts
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Curves.GlobalStep
open scoped Pointwise

universe u

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem isUnitIn_mul {S : Subalgebra k L} {a b : L} (ha : IsUnitIn S a) (hb : IsUnitIn S b) : IsUnitIn S (a * b) :=
  ⟨S.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact S.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_pow {S : Subalgebra k L} {a : L} (ha : IsUnitIn S a) (n : ℕ) : IsUnitIn S (a ^ n) :=
  ⟨S.pow_mem ha.1 n, pow_ne_zero n ha.2.1, by rw [← inv_pow]; exact S.pow_mem ha.2.2 n⟩

end

theorem normalizedBlowupDescends : NormalizedBlowupDescends.{u} := by
  intro k K _ _ _ _ W hW w A hA hAW hcen L _ _ _ _ _ _ At hAt S hSloc hSfrac Co r x' α s hCo hx'
    hSint hAtS h2 h3 h4 Sβ hSβfin hSβA h5 h5' h6
  have := perfectBaseField_of_charZero' k
  classical
  haveI : IsLocalRing S := hSloc
  have hAAt : ∀ a ∈ A, algebraMap K L a ∈ At := fun a ha => by
    rw [← SetLike.mem_coe, hAt]; exact algebraMap_mem_integralClosureInField A ha
  have hAS : ∀ a ∈ A, algebraMap K L a ∈ S := fun a ha => hAtS (hAAt a ha)
  obtain ⟨vt, hv1, hvS, hvmul, hvnon, hvA⟩ := h6
  have hvs : ∀ c ∈ Co, vt (algebraMap K L (s c)) ≠ 0 := fun c hc => by
    rw [hvA _ (h3 c hc).2.1]; exact h5' c hc
  obtain ⟨G, hGfin, hGAt, hG0, hGσ, hSG, ⟨M, hM⟩, hSQ, j0, hj0G, hj00, hdivj, hj0m⟩ :=
    galoisStableIdealChart k K A hA L At hAt S hSloc hSfrac Co r x' α s hCo hx' hSint hAtS h2 h3 h4 Sβ hSβfin hSβA h5 vt hv1
      hvS hvmul hvnon hvs
  obtain ⟨SA, hSAfin, hSAA, hSA0, hnbl, hprod, hSApow, hSAnorm⟩ :=
    invariantIdealDescends k K A hA L At hAt G hGfin hGAt hG0 hGσ
  obtain ⟨hD1, hD2, hD3⟩ := blowupExtendedIdealGaloisDescent k K A hA L At hAt SA hSAfin hSAA hSA0
  have hcen' := contractionOfPointIsCentre k K A hA L At hAt w hcen S hAtS vt hv1 hvS hvmul hvnon hvA hSQ
  set n := @Fintype.card (L ≃ₐ[K] L) (AlgEquiv.fintype K L) with hn

  have hpw : ∀ f : Fin (M * n) → K, (∀ i, f i ∈ spanIn A Sβ) →
      ∏ i, f i ∈ spanIn A SA := by
    intro f hf
    rw [← (finProdFinEquiv).prod_comp, Fintype.prod_prod_type_right]
    refine hprod (fun v => ∏ u, f (finProdFinEquiv (u, v))) fun v => ⟨?_, ?_⟩
    · exact A.prod_mem fun u _ => mem_of_mem_spanIn_of_subset A hSβA (hf _)
    · exact hM _ fun u => hf _

  let JA : IdealSheaf k K := fun R => spanIn R SA
  have hAle : ∀ A', spec A' ⊆ spec A → A ≤ A' := fun A' h x hx =>
    Localizations.mem_iff_forall_mem_spec.2 (fun R hR => Localizations.le_of_mem_spec (h hR) hx)
  have hJA : IsCoherentIdeal (spec A) JA := fun A' _ hsub =>
    ⟨SA, hSAfin, fun x hx => hAle A' hsub (hSAA hx), hSA0, fun R _ => rfl⟩
  have hvarA : IsNormalVariety (spec A) := (ChartProperties.normalVarietyProperties k).spec_var hA
  obtain ⟨hJidl, hJeq, hJcos, -⟩ := (ChartProperties.closureExtensionProperties k) hW hvarA hJA
  have hopen : IsOpenSubspace (spec A) W := ⟨hAW, fun R hR => ⟨A, hA, hR, subset_rfl⟩⟩
  have hres := ((ChartProperties.normalizedBlowupChartDescription k).res hW hJidl hopen).1
  have hcong : normalizedBlowup (spec A) (extendByClosure (spec A) JA) = normalizedBlowup (spec A) JA :=
    (ChartProperties.normalizedBlowupChartDescription k).congr (fun R hR => hJeq R hR)
  have hSa : S ∈ normalizedBlowup (spec At) (fun R => spanIn R (algebraMap K L '' SA)) := by rw [hnbl]; exact hSG
  have hcS : contraction (K := K) S ∈ normalizedBlowup (spec A) JA := hD1 S hSa

  obtain ⟨t, ht, htU0⟩ := exists_mem_span_norm_div_pow_isUnitIn (K := K) At hGfin hGσ S hj0G hj00 hdivj
  have htU : IsUnitIn S (algebraMap K L (Algebra.norm K t) / j0 ^ n) := by
    convert htU0 using 3
  have hGpow : ∀ m : ℕ, ∀ x ∈ G ^ m, x / j0 ^ m ∈ S := by
    intro m
    induction m with
    | zero => intro x hx; rw [pow_zero, Set.mem_one] at hx; rw [hx, pow_zero, div_one]; exact S.one_mem
    | succ m ih =>
      intro x hx
      rw [pow_succ] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hx
      have : a * b / j0 ^ (m + 1) = (a / j0 ^ m) * (b / j0) := by
        rw [pow_succ]; field_simp
      rw [this]; exact S.mul_mem (ih a ha) (hdivj b hb)
  have hspanG : ∀ y ∈ Submodule.span At (G ^ n), y / j0 ^ n ∈ S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hGpow n x hx
    | zero => rw [zero_div]; exact S.zero_mem
    | add x y _ _ hx hy => rw [add_div]; exact S.add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]; exact S.mul_mem (hAtS a.2) hx
  have hj0n0 : j0 ^ n ≠ 0 := pow_ne_zero _ hj00
  have hspanEq : spanIn S (algebraMap K L '' SA) = spanIn S {j0 ^ n} := by
    unfold spanIn
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨f, hf, rfl⟩
      have h := hSApow f hf
      rw [SetLike.mem_coe, Submodule.span_pow] at h
      have hq := hspanG _ h
      refine Submodule.mem_span_singleton.2 ⟨⟨_, hq⟩, ?_⟩
      rw [Subalgebra.smul_def, smul_eq_mul]; field_simp
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      have hN : algebraMap K L (Algebra.norm K t) ∈ spanIn S (algebraMap K L '' SA) :=
        algebraMap_mem_spanIn_image hAS (hSAnorm t ht)
      have hNe : algebraMap K L (Algebra.norm K t) ≠ 0 := by
        intro h0; apply htU.2.1; rw [h0, zero_div]
      have hmem := Submodule.smul_mem (Submodule.span S (algebraMap K L '' SA))
        (⟨_, htU.2.2⟩ : S) hN
      have heq : ((⟨_, htU.2.2⟩ : S) • algebraMap K L (Algebra.norm K t)) = j0 ^ n := by
        rw [Subalgebra.smul_def, smul_eq_mul]; field_simp
      rw [heq] at hmem; exact hmem

  refine ⟨SA, extendByClosure (spec A) JA, hSAfin, hSAA, hSA0, ⟨M * n, hpw⟩, hJidl, fun R hR => hJeq R hR,
    fun π hπ hc => hJcos π hπ hc, hSa, ?_, ?_, hcen', ?_, ?_, ?_⟩
  · intro R hR
    constructor
    · rintro ⟨R0, hR0, hdom⟩
      have h' : R ∈ normalizedBlowup (spec A) (extendByClosure (spec A) JA) := by rw [hres]; exact ⟨hR, R0, hR0, hdom⟩
      rw [hcong] at h'
      exact hD2 R h'
    · rintro ⟨p, hp, rfl⟩
      have h' := hD1 p hp
      rw [← hcong, hres] at h'
      exact h'.2
  · have h' := hD1 S hSa
    rw [← hcong, hres] at h'
    exact h'.1
  · intro p hp he
    exact hD3 S hSa p hp he.symm
  · obtain ⟨u, e, hu⟩ := pow_unit_mul_monomial (S := S) (x' := x') n hj0m
    exact ⟨u, e, hu.1, hu.2.1, hu.2.2.1, by rw [hspanEq, hu.2.2.2]⟩
  · intro h hh
    obtain ⟨R0, hR0, jA, hjA, hjA0, T, hT, hST, hdom⟩ := hcS
    subst hT
    have hAR0 : A ≤ R0 := Localizations.le_of_mem_spec hR0
    have hR0N : IsNormal R0 := NormalizedBlowupChartDescription.isNormal_of_mem_spec hA.2.2 hR0
    have hIR0 : spanIn R0 SA ⊆ R0 := fun y hy => mem_of_mem_spanIn_of_subset R0 (fun x hx => hAR0 (hSAA hx)) hy
    have hjAR0 : jA ∈ R0 := hIR0 hjA
    have hR0S : ∀ a ∈ R0, algebraMap K L a ∈ S := fun a ha => hdom.1 ha
    have hcontr : ∀ {x : K}, x ∈ contraction (K := K) S → algebraMap K L x ∈ S := fun hx => hx
    have hTle := Localizations.le_of_mem_spec hST

    have hv : ∃ v : L, IsUnitIn S v ∧ algebraMap K L jA = v * j0 ^ n := by
      have h1 : algebraMap K L jA ∈ spanIn S (algebraMap K L '' SA) := algebraMap_mem_spanIn_image hR0S hjA
      rw [hspanEq] at h1
      obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 h1
      rw [Subalgebra.smul_def, smul_eq_mul] at hq
      have h2 : j0 ^ n ∈ spanIn S (algebraMap K L '' SA) := by
        rw [hspanEq]; exact Submodule.subset_span rfl
      have hsub : spanIn S (algebraMap K L '' SA) ⊆ spanIn S {algebraMap K L jA} := by
        unfold spanIn
        intro y hy
        refine (Submodule.span_le.2 ?_) hy
        rintro _ ⟨f, hf, rfl⟩
        have hfT : f / jA ∈ normalization (Algebra.adjoin k ((R0 : Set K) ∪ (fun f => f / jA) '' spanIn R0 SA)) :=
          NormalizedBlowupChartDescription.le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨f, Submodule.subset_span hf, rfl⟩))
        have hfS : algebraMap K L (f / jA) ∈ S := hcontr (hTle hfT)
        refine Submodule.mem_span_singleton.2 ⟨⟨_, hfS⟩, ?_⟩
        rw [Subalgebra.smul_def, smul_eq_mul]
        show algebraMap K L (f / jA) * algebraMap K L jA = algebraMap K L f
        rw [← map_mul, div_mul_cancel₀ _ hjA0]
      obtain ⟨q', hq'⟩ := Submodule.mem_span_singleton.1 (hsub h2)
      rw [Subalgebra.smul_def, smul_eq_mul] at hq'
      have hjAL : algebraMap K L jA ≠ 0 := (_root_.map_ne_zero _).2 hjA0
      have hqq : (q : L) * q' = 1 := by
        have : algebraMap K L jA = (q : L) * q' * algebraMap K L jA := by
          conv_lhs => rw [← hq, ← hq']
          ring
        field_simp at this
        linear_combination this.symm
      refine ⟨q, ⟨q.2, left_ne_zero_of_mul_eq_one hqq, ?_⟩, hq.symm⟩
      rw [inv_eq_of_mul_eq_one_right hqq]; exact q'.2
    obtain ⟨v, hvU, hve⟩ := hv
    obtain ⟨-, -, hfr⟩ := Localizations.mem_spec_iff.1 hST
    obtain ⟨a, haT, b, hbT, hbU, rfl⟩ := hfr h hh
    obtain ⟨ma, hma⟩ := exists_mul_pow_mem_of_mem_normalize R0 hR0N hIR0 hjAR0 hjA0 haT
    obtain ⟨mb, hmb⟩ := exists_mul_pow_mem_of_mem_normalize R0 hR0N hIR0 hjAR0 hjA0 hbT
    have ha' : a * jA ^ (ma + mb) ∈ R0 := by
      rw [pow_add, ← mul_assoc]; exact R0.mul_mem hma (R0.pow_mem hjAR0 _)
    have hb' : b * jA ^ (ma + mb) ∈ R0 := by
      rw [add_comm ma, pow_add, ← mul_assoc]; exact R0.mul_mem hmb (R0.pow_mem hjAR0 _)
    obtain ⟨-, -, hR0fr⟩ := Localizations.mem_spec_iff.1 hR0
    obtain ⟨a1, ha1, s1, hs1, hs1U, ha1e⟩ := hR0fr _ ha'
    obtain ⟨b1, hb1, s2, hs2, hs2U, hb1e⟩ := hR0fr _ hb'
    have hs10 : s1 ≠ 0 := hs1U.2.1
    have hs20 : s2 ≠ 0 := hs2U.2.1
    have hb0 : b ≠ 0 := hbU.2.1
    have hjm0 : jA ^ (ma + mb) ≠ 0 := pow_ne_zero _ hjA0
    have ha1v : a1 = a * jA ^ (ma + mb) * s1 := by rw [ha1e]; field_simp
    have hb1v : b1 = b * jA ^ (ma + mb) * s2 := by rw [hb1e]; field_simp
    refine ⟨a1 * s2, A.mul_mem ha1 hs2, b1 * s1, A.mul_mem hb1 hs1, ?_, ?_, ?_⟩
    · rw [hb1v]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb0 hjm0) hs20) hs10
    · rw [ha1v, hb1v]; field_simp
    ·
      have hUb : IsUnitIn S (algebraMap K L b) :=
        ⟨hcontr hbU.1, (_root_.map_ne_zero _).2 hb0, by rw [← map_inv₀]; exact hcontr hbU.2.2⟩
      have hUs : ∀ s', IsUnitIn R0 s' → IsUnitIn S (algebraMap K L s') := fun s' hs' =>
        ⟨hR0S _ hs'.1, (_root_.map_ne_zero _).2 hs'.2.1, by rw [← map_inv₀]; exact hR0S _ hs'.2.2⟩
      have hU := isUnitIn_mul (isUnitIn_mul (isUnitIn_mul hUb (isUnitIn_pow hvU (ma + mb))) (hUs s2 hs2U)) (hUs s1 hs1U)
      obtain ⟨u1, e1, hu1S, hu10, hu1i, hu1e⟩ :=
        pow_unit_mul_monomial (S := S) (x' := x') (ma + mb) (pow_unit_mul_monomial (S := S) (x' := x') n hj0m)
      refine ⟨_ * u1, e1, S.mul_mem hU.1 hu1S, mul_ne_zero hU.2.1 hu10, by rw [mul_inv]; exact S.mul_mem hU.2.2 hu1i, ?_⟩
      rw [mul_assoc _ u1, ← hu1e, hb1v, map_mul, map_mul, map_mul, map_pow, hve]
      ring

end Foliation.AllRanks.Local.FrameFreeCharts
