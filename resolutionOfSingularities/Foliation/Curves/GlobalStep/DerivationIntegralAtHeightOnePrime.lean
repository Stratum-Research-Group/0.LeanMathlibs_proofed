import Mathlib
import Foliation.Curves.GlobalStep.PreGoodStatements
import Foliation.Curves.GlobalStep.NormalisedValuationOfDVR
import Foliation.Curves.GlobalStep.SeidenbergIntegralClosure
import Foliation.Curves.GlobalStep.IntegralClosureOfChart
import Foliation.Curves.GlobalStep.HeightOnePrimeLyingOver
import Foliation.Curves.GlobalStep.ModelOffExceptionalLocus
import Foliation.Curves.GlobalStep.NormalisedValuationBasics

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels

universe u

theorem nonneg_add_abs_mul_of_mul_eq (m c n e : ℤ) (hm : 0 < m) (he : 0 ≤ e) (h : m * c = n * e) : 0 ≤ c + |n| * e := by
  by_contra hneg
  rw [not_le] at hneg
  have h2 : m * (c + |n| * e) < 0 := mul_neg_of_pos_of_neg hm hneg
  have h4 : 0 ≤ (n + |n|) * e := mul_nonneg (by linarith [neg_abs_le n]) he
  have h5 : |n| * e ≤ m * (|n| * e) := le_mul_of_one_le_left (mul_nonneg (abs_nonneg n) he) (by omega)
  nlinarith

theorem derivation_logDer_mem_localizationAt_heightOne {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K)
    (X W V : Model k K) (hXv : IsNormalVariety X) (hZ3 : ∀ R ∈ X, (¬ InLogCanonicalLocus k D R ↔ (1 : K) ∉ nonGoodLocusIdeal D X R))
    (hW : IsPrincipalizingBlowupModel D X W) (hpg : IsPreGood D X W V)
    (A : Subalgebra k K) (hA : IsAffineChart A) (hAV : spec A ⊆ V)
    (l : K) (hl : ∀ R ∈ spec A, ∀ R₀ ∈ X, Dominates R R₀ → IsLocalGeneratorAt k D R₀ l)
    (m : ℕ) (G : K) (hm : 0 < m) (hG : ∀ R ∈ spec A, IsDeltaLocalEquation D X W m R G)
    (r : ℕ) (T : Fin r → K) (hT0 : ∀ i, T i ≠ 0)
    (hTE : ∀ E, IsPrimeDivisorPoint W E → E ∈ spec A → E ∉ preimageNonGoodLocus D X W → ∀ i, T i ∈ E ∧ (T i)⁻¹ ∈ E)
    {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (g : L) (t : Fin r → L) (hg : g ^ m = algebraMap K L G) (ht : ∀ i, t i ^ m = algebraMap K L (T i))
    (hadj : IntermediateField.adjoin K (insert g (Set.range t)) = ⊤)
    (δ : Derivation k L L) (hδ : ∀ a : K, δ (algebraMap K L a) = g⁻¹ * algebraMap K L (l * D a))
    (A' : Subalgebra k L) (hmem : ∀ x, x ∈ A' ↔ IsIntegral A x) (hA'ch : IsAffineChart A')
    (P : Ideal A') [hP : P.IsPrime] (hP1 : P.height = 1) :
    (∀ x ∈ A', δ x ∈ localizationAt A' P) ∧ ∀ f : L, f ≠ 0 →
      ((∀ R ∈ spec A, (∀ a : A, (a : K) ∈ nonUnits R ↔ ∃ b : A', (b : L) = algebraMap K L a ∧ b ∈ P) →
        R ∉ preimageNonGoodLocus D X W) → f ∈ localizationAt A' P ∧ f⁻¹ ∈ localizationAt A' P) →
      δ f * f⁻¹ ∈ localizationAt A' P := by
  have := perfectBaseField_of_charZero' k
  obtain ⟨hA'n, hA'fr, hA'ic, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isNoetherian_isNormal_finiteType_of_isChart hA'ch
  have hP0 : P ≠ ⊥ := by
    intro h; rw [h, Ideal.height_bot] at hP1; exact zero_ne_one hP1
  set E' := localizationAt A' P with hE'def
  have hE'pt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint E' := ⟨A', hA'ch, P, hP, rfl⟩
  obtain ⟨-, hE'norm, hE'frac, -, -, -, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocal_isNormal_essFiniteType_of_isPoint hE'pt
  have hE'dvr := (isDVR_localizationAt_of_isChart_height_le_one hA'ch P hP1.le hP0).1
  obtain ⟨μ', hμ'⟩ := exists_isNormalizedValuationOf_of_isDVR E' hE'frac
  have hA'E' : ∀ x ∈ A', x ∈ E' := fun x hx => le_localizationAt A' P hx
  have hinvE' : ∀ b : A', b ∉ P → (b : L)⁻¹ ∈ E' := fun b hb =>
    Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  have hE'loc : ∀ z ∈ E', ∃ a b : A', b ∉ P ∧ z = (a : L) / b := fun z hz =>
    (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hP).1 hz
  let φ : A →+* A' := RingHom.codRestrict ((algebraMap K L).comp (algebraMap A K)) A'
    (fun a => (hmem _).2 (isIntegral_algebraMap (R := A) (x := a)))
  have hφ : ∀ a : A, (φ a : L) = algebraMap K L (a : K) := fun _ => rfl
  obtain ⟨hq1, hq0⟩ := comap_height_eq_one_of_integralClosure A hA A' hmem hA'n P hP1 φ hφ
  set q := P.comap φ with hqdef
  have hq : q.IsPrime := Ideal.comap_isPrime φ P
  set E := localizationAt A q with hEdef
  have hEspec : E ∈ spec A := ⟨q, hq, rfl⟩
  obtain ⟨hEdvr, hEdim⟩ := isDVR_localizationAt_of_isChart_height_le_one hA q hq1.le hq0
  have hEdim1 : ringKrullDim E = 1 := by rw [hEdim, hq1]; rfl
  have hEW : E ∈ W := hpg.1.1 (hAV hEspec)
  have hEprime : IsPrimeDivisorPoint W E := ⟨hEW, hEdim1⟩
  obtain ⟨-, -, hEfrac, hEnoeth, -, -, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocal_isNormal_essFiniteType_of_isPoint ⟨A, hA, hEspec⟩
  obtain ⟨ν, hν⟩ := exists_isNormalizedValuationOf_of_isDVR E hEfrac
  have hAE : ∀ a : A, (a : K) ∈ E := fun a => le_localizationAt A q a.2
  have hEE' : ∀ x ∈ E, algebraMap K L x ∈ E' := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hq).1 hx
    rw [map_div₀, ← hφ, ← hφ, div_eq_mul_inv]
    exact E'.mul_mem (hA'E' _ (φ a).2) (hinvE' (φ b) hb)
  let ι : K →ₐ[k] L := IsScalarTower.toAlgHom k K L
  set O : Subalgebra k L := E.map ι with hOdef
  have hOmem : ∀ x ∈ E, algebraMap K L x ∈ O := fun x hx => ⟨x, hx, rfl⟩
  have hOE' : O ≤ E' := by rintro _ ⟨x, hx, rfl⟩; exact hEE' x hx
  have hOn : IsNoetherianRing O :=
    isNoetherianRing_of_ringEquiv E (E.equivMapOfInjective ι (algebraMap K L).injective).toRingEquiv
  have hA'O : ∀ x ∈ A', IsIntegral O x := fun x hx =>
    isIntegral_of_ringHom_compatible (RingHom.codRestrict ((algebraMap K L).comp (algebraMap A K)) O
      (fun a => hOmem _ (hAE a))) (fun _ => rfl) ((hmem x).1 hx)
  have hquot : ∀ Θ : Derivation k L L, (∀ x ∈ A', Θ x ∈ E') → ∀ z ∈ E', Θ z ∈ E' := by
    intro Θ hΘ z hz
    obtain ⟨a, b, hb, rfl⟩ := hE'loc z hz
    have hb0 : (b : L) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact P.zero_mem)
    have e : Θ ((a : L) / b) = ((b : L) * Θ a - a * Θ b) * ((b : L)⁻¹) ^ 2 := by
      rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
    rw [e]
    refine E'.mul_mem (E'.sub_mem (E'.mul_mem (hA'E' _ b.2) (hΘ _ a.2))
      (E'.mul_mem (hA'E' _ a.2) (hΘ _ b.2))) (E'.pow_mem (hinvE' b hb) 2)
  have hG0 : G ≠ 0 := (hG E hEspec).1
  have hg0 : g ≠ 0 := by
    intro h; rw [h, zero_pow hm.ne'] at hg; exact hG0 ((map_eq_zero _).1 hg.symm)
  have ht0 : ∀ i, t i ≠ 0 := by
    intro i h; have := ht i; rw [h, zero_pow hm.ne'] at this; exact hT0 i ((map_eq_zero _).1 this.symm)
  have hintE' : ∀ x : L, IsIntegral O x → x ∈ E' := fun x hx =>
    hE'norm x (isIntegral_of_subring_le (S := O.toSubring) (T := E'.toSubring) hOE' hx)

  by_cases hEZ : E ∈ preimageNonGoodLocus D X W
  ·
    obtain ⟨-, R₀, hR₀X, hdom, hnlc⟩ := hEZ
    have hphi : OrderOfDerivationEq ν (fun a => l * D a) m (ν G) :=
      ((hG E hEspec).2 E hEprime le_rfl ν hν R₀ hR₀X (valuationDominates_of_dominates hν hdom)).2 hnlc l
        (hl E hEspec R₀ hR₀X hdom)
    obtain ⟨a, hGa, hlow⟩ := exists_val_eq_mul_of_orderOfDerivationEq ν _ m hm G hG0 hphi
    obtain ⟨s, hs⟩ := hν.2 1
    have hs' : ν s = 1 := by rw [hs]; rfl
    have hs0 : s ≠ 0 := by intro h; rw [h, AddValuation.map_zero] at hs; exact WithTop.top_ne_coe hs
    have hsE : s ∈ E := (mem_iff_nonneg_of_isNormalizedValuationOf hν s).2 (by rw [hs']; exact zero_le_one)

    have hθ₀ : ∀ f : K, f ≠ 0 → s ^ (-a) * (l * D f) * f⁻¹ ∈ E := by
      intro f hf
      have hl' : ν f + (a : WithTop ℤ) ≤ ν (l * D f) := hlow f hf
      rw [SetLike.mem_coe.symm, mem_iff_nonneg_of_isNormalizedValuationOf hν, AddValuation.map_mul, AddValuation.map_mul,
        AddValuation.map_inv, val_zpow_of_val_eq_one ν s hs' (-a)]
      obtain ⟨c, hc⟩ := exists_intCast_eq_of_ne_top ((ν.ne_top_iff).mpr hf)
      rw [hc] at hl' ⊢
      by_cases ht : ν (l * D f) = ⊤
      · rw [ht, WithTop.add_top, WithTop.top_add]; exact le_top
      obtain ⟨d, hd⟩ := exists_intCast_eq_of_ne_top ht
      rw [hd] at hl' ⊢
      have h1 : c + a ≤ d := by exact_mod_cast hl'
      rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, ← WithTop.coe_add]
      exact_mod_cast (by omega : (0 : ℤ) ≤ -a + d + -c)
    have hθ₀E : ∀ f ∈ E, s ^ (-a) * (l * D f) ∈ E := by
      intro f hf
      by_cases hf0 : f = 0
      · rw [hf0, D.map_zero, mul_zero, mul_zero]; exact E.zero_mem
      have := E.mul_mem (hθ₀ f hf0) hf
      rwa [mul_assoc, inv_mul_cancel₀ hf0, mul_one] at this
    let Θ : Derivation k L L := (algebraMap K L (s ^ (-a)) * g) • δ
    have hΘapp : ∀ z, Θ z = algebraMap K L (s ^ (-a)) * g * δ z := fun z => rfl
    have hΘK : ∀ x : K, Θ (algebraMap K L x) = algebraMap K L (s ^ (-a) * (l * D x)) := by
      intro x
      rw [hΘapp, hδ, mul_assoc, ← mul_assoc g, mul_inv_cancel₀ hg0, one_mul]
      simp only [RingHom.map_mul]

    have hS0 : algebraMap K L s ≠ 0 := (map_ne_zero _).2 hs0
    have hsE' : algebraMap K L s ∈ E' := hEE' s hsE
    obtain ⟨e, he⟩ := exists_intCast_eq_of_ne_top ((μ'.ne_top_iff).mpr hS0)
    have he0 : 0 ≤ e := by
      have := (mem_iff_nonneg_of_isNormalizedValuationOf hμ' _).1 hsE'; rw [he] at this; exact_mod_cast this
    have hepos : 0 < e := by
      rcases he0.lt_or_eq with h | h
      · exact h
      exfalso
      obtain ⟨a₁, b₁, hb₁, hsab⟩ := (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hq).1 hsE
      have hb₁0 : (b₁ : K) ≠ 0 := Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.coe_ne_zero_of_not_mem hb₁
      have hb₁u : IsUnitIn E (b₁ : K) := by
        by_contra h'; exact hb₁ ((Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_iff_not_isUnitIn_localizationAt hq b₁).2 h')
      have hνb₁ : ν b₁ = 0 := val_eq_zero_of_mem_of_inv_mem hν hb₁u.2.1 hb₁u.1 hb₁u.2.2
      have hsa : (a₁ : K) = s * b₁ := by rw [hsab, div_mul_cancel₀ _ hb₁0]
      have hνa₁ : ν a₁ = 1 := by rw [hsa, AddValuation.map_mul, hs', hνb₁, add_zero]
      have ha₁q : a₁ ∈ q := by
        rw [Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_iff_not_isUnitIn_localizationAt hq a₁]
        intro hu
        have := val_eq_zero_of_mem_of_inv_mem hν hu.2.1 hu.1 hu.2.2
        rw [hνa₁] at this; exact one_ne_zero this
      have hφa₁ : ¬ IsUnitIn E' (φ a₁ : L) := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_iff_not_isUnitIn_localizationAt hP (φ a₁)).1 ha₁q
      have hφb₁ : IsUnitIn E' (φ b₁ : L) := by
        by_contra h'; exact hb₁ ((Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_iff_not_isUnitIn_localizationAt hP (φ b₁)).2 h')
      have hμb₁ : μ' (φ b₁ : L) = 0 := val_eq_zero_of_mem_of_inv_mem hμ' hφb₁.2.1 hφb₁.1 hφb₁.2.2
      have hμa₁ : μ' (φ a₁ : L) = 0 := by
        rw [hφ, hsa, map_mul, AddValuation.map_mul, he, ← h, ← hφ, hμb₁]; rfl
      apply hφa₁
      have hφa₁0 : (φ a₁ : L) ≠ 0 := by
        rw [hφ, hsa, map_mul]; exact mul_ne_zero hS0 ((map_ne_zero _).2 hb₁0)
      obtain ⟨h1, h2⟩ := mem_and_inv_mem_of_val_eq_zero hμ' hμa₁
      exact ⟨h1, hφa₁0, h2⟩
    have hrel : ∀ x : K, ∀ n : ℤ, ν x = n → μ' (algebraMap K L x) = ((n * e : ℤ) : WithTop ℤ) :=
      fun x n hx => val_algebraMap_eq_mul_ramification hν hμ' hEE' hs' he hx

    obtain ⟨cg, hcg⟩ := exists_intCast_eq_of_ne_top ((μ'.ne_top_iff).mpr hg0)
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    have hcgv : cg = a * e := by
      have h1 : μ' (g ^ m) = m • μ' g := AddValuation.map_pow _ _ _
      rw [hg, hrel G _ hGa, hcg, ← WithTop.coe_nsmul] at h1
      have h2 := WithTop.coe_injective h1
      simp only [nsmul_eq_mul] at h2
      exact mul_left_cancel₀ hm'.ne' (by linarith)

    let yy : Fin (r + 1) → L := Fin.cons g t
    let Y : Fin (r + 1) → K := Fin.cons G T
    have hyY : ∀ j, yy j ^ m = algebraMap K L (Y j) := by
      intro j; refine Fin.cases ?_ (fun i => ?_) j
      · simpa [yy, Y] using hg
      · simpa [yy, Y] using ht i
    have hY0 : ∀ j, Y j ≠ 0 := by
      intro j; refine Fin.cases ?_ (fun i => ?_) j
      · simpa [Y] using hG0
      · simpa [Y] using hT0 i
    have hyy0 : ∀ j, yy j ≠ 0 := by
      intro j; refine Fin.cases ?_ (fun i => ?_) j
      · simpa [yy] using hg0
      · simpa [yy] using ht0 i
    have hN : ∀ j, ∃ N : ℕ, 0 ≤ μ' (yy j * algebraMap K L s ^ N) := by
      intro j
      obtain ⟨n, hn⟩ := exists_intCast_eq_of_ne_top ((ν.ne_top_iff).mpr (hY0 j))
      obtain ⟨c, hc⟩ := exists_intCast_eq_of_ne_top ((μ'.ne_top_iff).mpr (hyy0 j))
      have h1 : μ' (yy j ^ m) = m • μ' (yy j) := AddValuation.map_pow _ _ _
      rw [hyY j, hrel _ _ hn, hc, ← WithTop.coe_nsmul] at h1
      have h1' := WithTop.coe_injective h1
      simp only [nsmul_eq_mul] at h1'
      refine ⟨n.natAbs, ?_⟩
      rw [AddValuation.map_mul, AddValuation.map_pow, hc, he, ← WithTop.coe_nsmul, ← WithTop.coe_add]
      have : (0 : ℤ) ≤ c + n.natAbs • e := by
        rw [nsmul_eq_mul, Int.natCast_natAbs]
        exact nonneg_add_abs_mul_of_mul_eq m c n e hm' he0 h1'.symm
      exact_mod_cast this
    choose N hN using hN
    let y : Fin (r + 1) → L := fun j => yy j * algebraMap K L s ^ N j
    have hy0 : ∀ j, y j ≠ 0 := fun j => mul_ne_zero (hyy0 j) (pow_ne_zero _ hS0)
    have hyE' : ∀ j, y j ∈ E' := fun j => (mem_iff_nonneg_of_isNormalizedValuationOf hμ' _).2 (hN j)
    have hℓyy : ∀ j, Θ (yy j) * (yy j)⁻¹ =
        algebraMap K L (s ^ (-a) * (l * D (Y j)) * (Y j)⁻¹ * algebraMap k K ((m : k)⁻¹)) := by
      intro j
      have h := derivation_apply_eq_mul_logDer_pow Θ m hm (yy j)
      rw [hyY j, hΘK] at h
      rw [h, mul_comm (yy j), mul_assoc, mul_inv_cancel₀ (hyy0 j), mul_one]
      simp only [map_mul, map_inv₀, ← IsScalarTower.algebraMap_apply k K L]
    have hℓs : Θ (algebraMap K L s) * (algebraMap K L s)⁻¹ =
        algebraMap K L (s ^ (-a) * (l * D s) * s⁻¹) := by
      rw [hΘK, map_mul (algebraMap K L) _ s⁻¹, map_inv₀]
    have hNE : ∀ n : ℕ, (n : K) ∈ E := fun n => by
      have := E.algebraMap_mem (n : k); rwa [map_natCast] at this
    have hyO : ∀ j, ∃ c ∈ O, Θ (y j) = y j * c := by
      intro j
      refine ⟨algebraMap K L (s ^ (-a) * (l * D (Y j)) * (Y j)⁻¹ * algebraMap k K ((m : k)⁻¹) +
        (N j : K) * (s ^ (-a) * (l * D s) * s⁻¹)), hOmem _ (E.add_mem
          (E.mul_mem (hθ₀ _ (hY0 j)) (E.algebraMap_mem _)) (E.mul_mem (hNE _) (hθ₀ s hs0))), ?_⟩
      have h1 : Θ (y j) * (y j)⁻¹ = Θ (yy j) * (yy j)⁻¹ +
          (N j : L) * (Θ (algebraMap K L s) * (algebraMap K L s)⁻¹) := by
        show Θ (yy j * algebraMap K L s ^ N j) * (yy j * algebraMap K L s ^ N j)⁻¹ = _
        rw [derivation_logDer_mul Θ (hyy0 j) (pow_ne_zero _ hS0), derivation_logDer_pow Θ hS0]
      have h2 : algebraMap K L (s ^ (-a) * (l * D (Y j)) * (Y j)⁻¹ * algebraMap k K ((m : k)⁻¹) +
          (N j : K) * (s ^ (-a) * (l * D s) * s⁻¹)) = algebraMap K L (s ^ (-a) * (l * D (Y j)) * (Y j)⁻¹ *
          algebraMap k K ((m : k)⁻¹)) + (N j : L) * algebraMap K L (s ^ (-a) * (l * D s) * s⁻¹) := by
        simp only [RingHom.map_add, RingHom.map_mul, map_natCast]
      rw [h2, ← hℓyy j, ← hℓs, ← h1, mul_comm (Θ (y j)), ← mul_assoc, mul_inv_cancel₀ (hy0 j), one_mul]
    have hfracZ : ∀ x : L, ∃ a ∈ Algebra.adjoin k ((O : Set L) ∪ Set.range y),
        ∃ b ∈ Algebra.adjoin k ((O : Set L) ∪ Set.range y), b ≠ 0 ∧ x = a / b := by
      refine fractionField_eq_top_of_base_and_generators _ (insert g (Set.range t)) (fun c => ?_) (fun z hz => ?_) hadj
      · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hEfrac c
        exact ⟨_, Algebra.subset_adjoin (Or.inl (hOmem a ha)), _,
          Algebra.subset_adjoin (Or.inl (hOmem b hb)), (map_ne_zero _).2 hb0, by rw [map_div₀]⟩
      · obtain ⟨j, rfl⟩ : ∃ j, z = yy j := by
          rcases hz with rfl | ⟨i, rfl⟩
          · exact ⟨0, by simp [yy]⟩
          · exact ⟨i.succ, by simp [yy]⟩
        refine ⟨y j, Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩), algebraMap K L s ^ N j,
          Algebra.subset_adjoin (Or.inl (O.pow_mem (hOmem s hsE) _)), pow_ne_zero _ hS0, ?_⟩
        show yy j = yy j * algebraMap K L s ^ N j / algebraMap K L s ^ N j
        rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hS0)]
    have hθO : ∀ x ∈ O, Θ x ∈ O := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hθ₀E x hx, (hΘK x).symm⟩
    have hcore : ∀ x ∈ A', Θ x ∈ E' := fun x hx =>
      derivation_mem_of_isIntegral_seidenberg O hOn y hfracZ Θ hθO hyO E' hOE' hyE' hE'norm x (hA'O x hx)
    have hΘE' := hquot Θ hcore
    have hlog : ∀ f : L, f ≠ 0 → Θ f * f⁻¹ ∈ E' :=
      logDer_mem_of_uniformizer_logDer_mem Θ E' μ' hμ' hΘE' (algebraMap K L s) e.toNat (by omega)
        (by rw [he, Int.toNat_of_nonneg he0]) (by rw [hℓs]; exact hOE' (hOmem _ (hθ₀ s hs0)))
    have hw : algebraMap K L (s ^ a) * g⁻¹ ∈ E' := by
      rw [SetLike.mem_coe.symm, mem_iff_nonneg_of_isNormalizedValuationOf hμ', AddValuation.map_mul, AddValuation.map_inv,
        hrel _ a (val_zpow_of_val_eq_one ν s hs' a), hcg, hcgv,
        ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, add_neg_cancel]
      exact le_refl _
    have hδf : ∀ f : L, f ≠ 0 → δ f * f⁻¹ ∈ E' := by
      intro f hf
      have e1 : δ f * f⁻¹ = (algebraMap K L (s ^ a) * g⁻¹) * (Θ f * f⁻¹) := by
        rw [hΘapp]
        have h1 : algebraMap K L (s ^ a) * algebraMap K L (s ^ (-a)) = 1 := by
          rw [← map_mul, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hs0), map_one]
        calc δ f * f⁻¹ = (algebraMap K L (s ^ a) * algebraMap K L (s ^ (-a))) * (g⁻¹ * g) * (δ f * f⁻¹) := by
              rw [h1, inv_mul_cancel₀ hg0]; ring
          _ = _ := by ring
      rw [e1]; exact E'.mul_mem hw (hlog f hf)
    refine ⟨fun x hx => ?_, fun f hf _ => hδf f hf⟩
    by_cases hx0 : x = 0
    · rw [hx0, map_zero]; exact E'.zero_mem
    · have := E'.mul_mem (hA'E' x hx) (hδf x hx0)
      rwa [mul_comm, mul_assoc, inv_mul_cancel₀ hx0, mul_one] at this
  ·
    obtain ⟨hEX, hElc⟩ := mem_base_of_not_mem_preimageNonGoodLocus D X W hXv hZ3 hW E hEW hEZ
    have hlDE : ∀ a ∈ E, l * D a ∈ E := (hl E hEspec E hEX (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_refl E)).1
    have hνG : ν G = 0 :=
      ((hG E hEspec).2 E hEprime le_rfl ν hν E hEX (valuationDominates_self_of_isNormalizedValuationOf hν)).1 hElc
    obtain ⟨hGE, hGiE⟩ := mem_and_inv_mem_of_val_eq_zero hν hνG
    let Θ : Derivation k L L := g • δ
    have hΘapp : ∀ z, Θ z = g * δ z := fun z => rfl
    have hΘK : ∀ a : K, Θ (algebraMap K L a) = algebraMap K L (l * D a) := by
      intro a; rw [hΘapp, hδ, ← mul_assoc, mul_inv_cancel₀ hg0, one_mul]
    let y : Fin (r + 1) → L := Fin.cons g t
    let Y : Fin (r + 1) → K := Fin.cons G T
    have hyY : ∀ j, y j ^ m = algebraMap K L (Y j) := by
      intro j; refine Fin.cases ?_ (fun i => ?_) j
      · simpa [y, Y] using hg
      · simpa [y, Y] using ht i
    have hYu : ∀ j, Y j ∈ E ∧ (Y j)⁻¹ ∈ E := by
      intro j; refine Fin.cases ?_ (fun i => ?_) j
      · simpa [Y] using And.intro hGE hGiE
      · simpa [Y] using hTE E hEprime hEspec hEZ i
    have hyO : ∀ j, ∃ c ∈ O, Θ (y j) = y j * c := by
      intro j
      refine ⟨algebraMap K L (l * D (Y j) * (Y j)⁻¹ * algebraMap k K ((m : k)⁻¹)), hOmem _
        (E.mul_mem (E.mul_mem (hlDE _ (hYu j).1) (hYu j).2) (E.algebraMap_mem _)), ?_⟩
      rw [derivation_apply_eq_mul_logDer_pow Θ m hm (y j), hyY j, hΘK]
      simp only [map_mul, map_inv₀, ← IsScalarTower.algebraMap_apply k K L]
    have hyint : ∀ j, IsIntegral O (y j) := by
      intro j
      refine ⟨Polynomial.X ^ m - Polynomial.C ⟨algebraMap K L (Y j), hOmem _ (hYu j).1⟩,
        Polynomial.monic_X_pow_sub_C _ hm.ne', ?_⟩
      simp [hyY j]
    have hfracU : ∀ x : L, ∃ a ∈ Algebra.adjoin k ((O : Set L) ∪ Set.range y),
        ∃ b ∈ Algebra.adjoin k ((O : Set L) ∪ Set.range y), b ≠ 0 ∧ x = a / b := by
      refine fractionField_eq_top_of_base_and_generators _ (insert g (Set.range t)) (fun c => ?_) (fun z hz => ?_) hadj
      · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hEfrac c
        exact ⟨_, Algebra.subset_adjoin (Or.inl (hOmem a ha)), _,
          Algebra.subset_adjoin (Or.inl (hOmem b hb)), (map_ne_zero _).2 hb0, by rw [map_div₀]⟩
      · have hzy : z ∈ Set.range y := by
          rcases hz with rfl | ⟨i, rfl⟩
          · exact ⟨0, Fin.cons_zero _ _⟩
          · exact ⟨i.succ, Fin.cons_succ _ _ _⟩
        exact ⟨z, Algebra.subset_adjoin (Or.inr hzy), 1, Subalgebra.one_mem _, one_ne_zero, by rw [div_one]⟩
    have hθO : ∀ a ∈ O, Θ a ∈ O := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨l * D x, hlDE x hx, (hΘK x).symm⟩
    have hcore : ∀ x ∈ A', Θ x ∈ E' := fun x hx =>
      derivation_mem_of_isIntegral_seidenberg O hOn y hfracU Θ hθO hyO E' hOE' (fun j => hintE' _ (hyint j)) hE'norm x (hA'O x hx)
    have hΘE' := hquot Θ hcore
    have hginv : g⁻¹ ∈ E' := by
      apply hintE'
      refine ⟨Polynomial.X ^ m - Polynomial.C ⟨algebraMap K L G⁻¹, hOmem _ hGiE⟩,
        Polynomial.monic_X_pow_sub_C _ hm.ne', ?_⟩
      simp [inv_pow, hg]
    have hδE' : ∀ z ∈ E', δ z ∈ E' := by
      intro z hz
      have : δ z = g⁻¹ * Θ z := by rw [hΘapp, ← mul_assoc, inv_mul_cancel₀ hg0, one_mul]
      rw [this]; exact E'.mul_mem hginv (hΘE' z hz)
    refine ⟨fun x hx => hδE' x (hA'E' x hx), fun f hf hcond => ?_⟩
    have hpt : ∀ R ∈ spec A, (∀ a : A, (a : K) ∈ nonUnits R ↔ ∃ b : A', (b : L) = algebraMap K L a ∧ b ∈ P) →
        R ∉ preimageNonGoodLocus D X W := by
      intro R hR hRa
      have hRE : R = E := by
        refine Desingularization.SemistableReduction.BirationalAlgebra.Localizations.eq_of_mem_spec_of_isUnitIn_iff hR hEspec (fun a => ?_)
        have h1 : (a : K) ∈ R := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR a.2
        have h2 : a ∈ q ↔ ¬ IsUnitIn E (a : K) := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_iff_not_isUnitIn_localizationAt hq a
        have h3 : a ∈ q ↔ ∃ b : A', (b : L) = algebraMap K L a ∧ b ∈ P := by
          constructor
          · intro ha; exact ⟨φ a, rfl, ha⟩
          · rintro ⟨b, hb, hbP⟩
            have : b = φ a := Subtype.ext hb
            rw [this] at hbP; exact hbP
        have h4 : (a : K) ∈ nonUnits R ↔ ¬ IsUnitIn R (a : K) := ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩
        exact not_iff_not.1 (h4.symm.trans ((hRa a).trans (h3.symm.trans h2)))
      rw [hRE]; exact hEZ
    obtain ⟨hfE, hfiE⟩ := hcond hpt
    exact E'.mul_mem (hδE' f hfE) hfiE

end Foliation.Curves.GlobalStep
