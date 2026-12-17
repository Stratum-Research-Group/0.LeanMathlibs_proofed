import Desingularization.MathlibCompat.PolynomialCoefficients
import Foliation.AllRanks.Local.IndEtale.NagataHenselSeparation
import Foliation.CodimOne.ExternalFacts.CitedStatements
import Foliation.CodimOne.PowerSeries.RegularityAndDerivations
import Foliation.Curves.Local.Derivations.MvPowerSeriesHenselian

universe u

namespace Foliation.AllRanks.Local.IndEtale

open Polynomial IsLocalRing

theorem nagata_mem_of_algebraic {A R : Type u} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R] [Algebra A R]
    [IsNoetherianRing A] [IsIntegrallyClosed A] [UniqueFactorizationMonoid R] [IsLocalRing R] [Algebra ℚ A]
    [Module.Flat A R] [FaithfulSMul A R]
    (hsq : ∀ q : R, Prime q → (∀ a : A, q ∣ algebraMap A R a → a = 0) ∨ ∃ π : A, Prime π ∧ q ∣ algebraMap A R π ∧
      (∀ a : A, q ∣ algebraMap A R a → π ∣ a) ∧ ¬ q ^ 2 ∣ algebraMap A R π)
    (hres : ∀ r : R, ∃ c : A, r - algebraMap A R c ∈ maximalIdeal R) (H : Subalgebra A R) [HenselianLocalRing H]
    (hdom : ∀ h : H, h ∈ maximalIdeal H ↔ (h : R) ∈ maximalIdeal R) {g : R} (hg : IsAlgebraic A g) : g ∈ H := by
  classical
  let Ω := AlgebraicClosure (FractionRing R)
  let K := FractionRing A
  have hinj : Function.Injective (algebraMap R Ω) := by
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) Ω]
    exact (algebraMap (FractionRing R) Ω).injective.comp (IsFractionRing.injective R _)
  have hA : Function.Injective (algebraMap A Ω) := by
    rw [IsScalarTower.algebraMap_eq A R Ω]; exact hinj.comp (FaithfulSMul.algebraMap_injective A R)
  haveI : FaithfulSMul A Ω := (faithfulSMul_iff_algebraMap_injective A Ω).2 hA
  letI : Algebra K Ω := FractionRing.liftAlgebra A Ω
  haveI : IsScalarTower A K Ω := FractionRing.isScalarTower_liftAlgebra A Ω
  haveI : CharZero A := algebraRat.charZero A
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  have hgΩ : IsIntegral K (algebraMap R Ω g) :=
    ((IsFractionRing.isAlgebraic_iff A K Ω).1 (hg.algHom (IsScalarTower.toAlgHom A R Ω))).isIntegral
  let L := IntermediateField.adjoin K {algebraMap R Ω g}
  haveI : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hgΩ
  have hLR : ∀ y : L, ∃ α β : R, β ≠ 0 ∧ L.val y * algebraMap R Ω β = algebraMap R Ω α := by
    have hK : ∀ x : K, algebraMap K Ω x ∈ (algebraMap (FractionRing R) Ω).fieldRange := by
      intro x
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
      rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      refine div_mem ?_ ?_ <;>
        exact ⟨algebraMap R _ (algebraMap A R _), by
          rw [← IsScalarTower.algebraMap_apply R (FractionRing R) Ω, ← IsScalarTower.algebraMap_apply]⟩
    have hle : L ≤ (algebraMap (FractionRing R) Ω).fieldRange.toIntermediateField hK :=
      IntermediateField.adjoin_simple_le_iff.2 ⟨algebraMap R _ g, (IsScalarTower.algebraMap_apply R _ Ω g).symm⟩
    intro y
    obtain ⟨w, hw⟩ := hle y.2
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) w
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    refine ⟨a, b, hb0, ?_⟩
    show (y : Ω) * _ = _
    rw [← hw, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      div_mul_cancel₀ _ (fun h => hb0 (hinj (by rw [h, _root_.map_zero])))]
  let g' : L := ⟨algebraMap R Ω g, IntermediateField.mem_adjoin_simple_self K _⟩
  obtain ⟨m, a, s, hs, hid⟩ := embeddingIdempotent_trace_expansion (A := A) L.val hinj
    (fun y hy => traceDual_mem_range L.val hinj hLR hsq hy) (g := g') (g0 := g) rfl
  exact mem_of_embeddingIdempotent L.val hinj hLR hres H hdom (g := g') rfl a s hs hid

section PS

variable {κ : Type u} [Field κ] [CharZero κ] {σ : Type} [Fintype σ]

theorem exists_not_dvd_pderiv_of_prime {π : MvPolynomial σ κ} (hπ : Prime π) : ∃ i, ¬ π ∣ MvPolynomial.pderiv i π := by
  classical
  have h0 : π.totalDegree ≠ 0 := by
    intro h
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h
    refine hπ.not_isUnit (h ▸ (IsUnit.mk0 _ fun hc => hπ.ne_zero (by rw [h, hc, _root_.map_zero])).map MvPolynomial.C)
  obtain ⟨d, hd, hdeg⟩ := Finset.exists_mem_eq_sup π.support (MvPolynomial.support_nonempty.2 hπ.ne_zero)
    (fun s => s.sum fun _ e => e)
  have hdeg' : π.totalDegree = d.sum fun _ e => e := hdeg
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (by rw [hdeg', (Finsupp.ext h : d = 0)]; simp)
  have hsum : ∀ e : σ →₀ ℕ, ((e + Finsupp.single i 1).sum fun _ n => n) = (e.sum fun _ n => n) + 1 := fun e => by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  have hne : MvPolynomial.pderiv i π ≠ 0 := by
    intro h
    have e : d - Finsupp.single i 1 + Finsupp.single i 1 = d :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
    have := MvPolynomial.coeff_pderiv (i := i) π (d - Finsupp.single i 1)
    rw [h, MvPolynomial.coeff_zero_apply, e] at this
    rcases mul_eq_zero.1 this.symm with h1 | h1
    · exact MvPolynomial.mem_support_iff.1 hd h1
    · exact Nat.cast_add_one_ne_zero _ h1
  refine ⟨i, fun hdvd => ?_⟩
  have h1 := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd hne
  obtain ⟨e, he, hedeg⟩ := Finset.exists_mem_eq_sup (MvPolynomial.pderiv i π).support
    (MvPolynomial.support_nonempty.2 hne) (fun s => s.sum fun _ e => e)
  have h2 : (MvPolynomial.pderiv i π).totalDegree = e.sum fun _ e => e := hedeg
  have h3 : e + Finsupp.single i 1 ∈ π.support := by
    rw [MvPolynomial.mem_support_iff] at he ⊢
    rw [MvPolynomial.coeff_pderiv] at he
    exact left_ne_zero_of_mul he
  have h4 := MvPolynomial.le_totalDegree h3
  rw [hsum] at h4
  omega

instance instFlatMvPowerSeriesOverMvPolynomial : Module.Flat (MvPolynomial σ κ) (MvPowerSeries σ κ) :=
  Module.Flat.of_linearEquiv (MvPowerSeries.toAdicCompletionAlgEquiv σ κ).toLinearEquiv

theorem mvPowerSeries_algebraMap_eq_coe (p : MvPolynomial σ κ) :
    algebraMap (MvPolynomial σ κ) (MvPowerSeries σ κ) p = (p : MvPowerSeries σ κ) := by
  simp [MvPowerSeries.algebraMap_apply']

instance instFaithfulSMulMvPolynomialMvPowerSeries : FaithfulSMul (MvPolynomial σ κ) (MvPowerSeries σ κ) :=
  (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h =>
    MvPolynomial.coe_injective σ κ (by rwa [mvPowerSeries_algebraMap_eq_coe, mvPowerSeries_algebraMap_eq_coe] at h)

theorem prime_mvPowerSeries_contraction_cases (q : MvPowerSeries σ κ) (hq : Prime q) :
    (∀ a : MvPolynomial σ κ, q ∣ algebraMap _ _ a → a = 0) ∨ ∃ π : MvPolynomial σ κ, Prime π ∧ q ∣ algebraMap _ _ π ∧
      (∀ a : MvPolynomial σ κ, q ∣ algebraMap _ _ a → π ∣ a) ∧ ¬ q ^ 2 ∣ algebraMap _ _ π := by
  let Q : Ideal (MvPowerSeries σ κ) := Ideal.span {q}
  haveI hQ : Q.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  let p := Q.comap (algebraMap (MvPolynomial σ κ) (MvPowerSeries σ κ))
  have hp : ∀ a, a ∈ p ↔ q ∣ algebraMap _ _ a := fun a => Ideal.mem_span_singleton
  by_cases h0 : p = ⊥
  · exact Or.inl fun a ha => by have := (hp a).2 ha; rwa [h0] at this
  obtain ⟨π, hπp, hπ⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot (Ideal.comap_isPrime _ Q) h0
  haveI hπ' : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  have heq : Ideal.span {π} = p := by
    by_contra hne
    haveI : Q.LiesOver p := ⟨rfl⟩
    obtain ⟨P₁, hlt, hP₁, hl⟩ := Ideal.exists_ideal_lt_liesOver_of_lt (p := Ideal.span {π}) (q := p) Q
      (lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).2 hπp) hne)
    have hP0 : P₁ ≠ ⊥ := fun hb => hπ.ne_zero (by
      have : π ∈ P₁.under (MvPolynomial σ κ) := hl.over ▸ Ideal.mem_span_singleton_self π
      rw [hb] at this
      exact FaithfulSMul.algebraMap_injective _ (MvPowerSeries σ κ) (by rw [_root_.map_zero]; exact this))
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.2 hP0)
    have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have h3 : Q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes Q Q
      (by rw [Ideal.minimalPrimes_eq_subsingleton_self]; rfl)
    have h4 : (1 : ℕ∞) + 1 ≤ 1 := le_trans (add_le_add_left (le_trans le_add_self h1) 1) (h2.trans h3)
    exact absurd h4 (by decide)
  have hdvd : ∀ a : MvPolynomial σ κ, q ∣ algebraMap _ _ a → π ∣ a := fun a ha =>
    Ideal.mem_span_singleton.1 (heq ▸ (hp a).2 ha)
  refine Or.inr ⟨π, hπ, (hp π).1 hπp, hdvd, fun ⟨t, ht⟩ => ?_⟩
  obtain ⟨i, hi⟩ := exists_not_dvd_pderiv_of_prime hπ
  refine hi (hdvd _ ?_)
  rw [mvPowerSeries_algebraMap_eq_coe, ← MvPowerSeries.pderiv_coe, ← mvPowerSeries_algebraMap_eq_coe, ht, pow_two, mul_assoc, Derivation.leibniz, smul_eq_mul,
    smul_eq_mul]
  exact dvd_add (dvd_mul_right _ _) ((dvd_mul_right _ _).mul_right _)

end PS

theorem algebraicPowerSeries_eq_henselisation : CodimOne.ExternalFacts.AlgebraicPowerSeriesIsHenselization.{u} := by
  intro κ _ _ N
  haveI hR : HenselianLocalRing (MvPowerSeries (Fin N) κ) := Curves.Local.Derivations.mvPowerSeries_henselian _ κ
  constructor
  · let H0 := Subalgebra.algebraicClosure (MvPolynomial (Fin N) κ) (MvPowerSeries (Fin N) κ)
    let H : Subalgebra κ (MvPowerSeries (Fin N) κ) := H0.restrictScalars κ
    have hu : ∀ h : H, IsUnit (h : MvPowerSeries (Fin N) κ) → IsUnit h := by
      intro h hh
      obtain ⟨v, hv⟩ := hh.exists_right_inv
      have hva : IsAlgebraic (MvPolynomial (Fin N) κ) v :=
        IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hh.ne_zero) h.2 (hv ▸ isAlgebraic_one)
      exact IsUnit.of_mul_eq_one (⟨v, hva⟩ : H) (Subtype.ext hv)
    haveI : IsLocalHom H.val.toRingHom := ⟨hu⟩
    haveI : IsLocalRing H := H.val.toRingHom.domain_isLocalRing
    have hmax : ∀ h : H, h ∈ maximalIdeal H ↔ (h : MvPowerSeries (Fin N) κ) ∈ maximalIdeal _ := fun h =>
      ⟨fun h1 h2 => h1 (hu h h2), fun h1 h2 => h1 (h2.map H.val)⟩
    refine ⟨H, rfl, ⟨fun f hf a₀ h1 h2 => ?_⟩, hmax⟩
    have hev : ∀ (g : H[X]) (x : H), (g.map H.val.toRingHom).eval (x : MvPowerSeries (Fin N) κ) = (g.eval x : H) :=
      fun g x => by rw [eval_map]; exact eval₂_at_apply H.val.toRingHom x
    obtain ⟨a, ha, ham⟩ := HenselianLocalRing.is_henselian (f.map H.val.toRingHom) (hf.map _) a₀
      (by rw [hev]; exact (hmax _).1 h1) (by rw [derivative_map, hev]; exact h2.map H.val)
    have hint : IsIntegral H0 a := ⟨f, hf, (eval_map H.val.toRingHom a (p := f)).symm.trans ha⟩
    haveI : Algebra.IsAlgebraic (MvPolynomial (Fin N) κ) H0 := ⟨fun x =>
      (isAlgebraic_algHom_iff H0.val Subtype.val_injective).1 x.2⟩
    have halg : IsAlgebraic (MvPolynomial (Fin N) κ) a := hint.isAlgebraic.restrictScalars _
    refine ⟨⟨a, halg⟩, Subtype.ext ?_, (hmax _).2 ham⟩
    rw [← hev]; exact ha
  · intro H hH ⟨hh, hdom⟩ g hg
    haveI : UniqueFactorizationMonoid (MvPowerSeries (Fin N) κ) := CodimOne.PowerSeries.mvPowerSeriesIsUFD κ (Fin N)
    letI : Algebra ℚ (MvPolynomial (Fin N) κ) := ((algebraMap κ _).comp (algebraMap ℚ κ)).toAlgebra
    let H' : Subalgebra (MvPolynomial (Fin N) κ) (MvPowerSeries (Fin N) κ) :=
      { H.toSubsemiring with algebraMap_mem' := fun p => hH ⟨p, (mvPowerSeries_algebraMap_eq_coe p).symm⟩ }
    haveI : HenselianLocalRing H' := hh
    refine nagata_mem_of_algebraic prime_mvPowerSeries_contraction_cases (fun r => ⟨MvPolynomial.C (MvPowerSeries.constantCoeff r), ?_⟩) H' hdom hg
    rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, mvPowerSeries_algebraMap_eq_coe]
    simp

end Foliation.AllRanks.Local.IndEtale
