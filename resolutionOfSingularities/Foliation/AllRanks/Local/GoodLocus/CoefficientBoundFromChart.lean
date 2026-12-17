import Mathlib
import Foliation.AllRanks.Local.GoodLocus.LocalizedDerivationBasis
import Foliation.AllRanks.Local.GoodLocus.TaylorMapStronglyGood
import Foliation.CodimOne.Local.DerivationExponentialFlowTaylor
import Foliation.AllRanks.Local.GoodLocus.PowerSeriesValuativeCriterion

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing MvPowerSeries Statement.RationalCharts CodimOne.PowerSeries

section Coeffs

variable {k B L : Type*} [Field k] [CommRing B] [IsDomain B] [Algebra k B] [Field L] [Algebra B L]
  [IsFractionRing B L] [Algebra k L] [IsScalarTower k B L]

theorem exists_coeffs_of_mem_span_fractionFieldExtensions {TT : Submodule B (Derivation k B B)} {ρ : ℕ} (δ : Module.Basis (Fin ρ) B TT)
    (θ : Derivation k L L) (hθ : θ ∈ Submodule.span L (fractionFieldExtensions (L := L) TT)) :
    ∃ c : Fin ρ → L, ∀ b : B, θ (algebraMap B L b) = ∑ j, c j * algebraMap B L ((δ j : Derivation k B B) b) := by
  classical
  induction hθ using Submodule.span_induction with
  | mem θ' h =>
    obtain ⟨η, hη, hext⟩ := h
    refine ⟨fun j => algebraMap B L (δ.repr ⟨η, hη⟩ j), fun b => ?_⟩
    have e : η = ∑ j, δ.repr ⟨η, hη⟩ j • (δ j : Derivation k B B) := by
      have := congrArg Subtype.val (δ.sum_repr ⟨η, hη⟩)
      rw [Submodule.coe_sum] at this
      simpa using this.symm
    rw [hext b]
    conv_lhs => rw [e]
    rw [derivation_sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul, map_mul]
  | zero => exact ⟨0, fun b => by simp⟩
  | add θ1 θ2 _ _ h1 h2 =>
    obtain ⟨c1, hc1⟩ := h1
    obtain ⟨c2, hc2⟩ := h2
    exact ⟨c1 + c2, fun b => by
      rw [Derivation.add_apply, hc1, hc2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp [_root_.add_mul]⟩
  | smul a θ1 _ h1 =>
    obtain ⟨c1, hc1⟩ := h1
    exact ⟨a • c1, fun b => by
      rw [Derivation.smul_apply, hc1, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp [_root_.mul_assoc]⟩

theorem inValuationRingSpan_of_coeffs_nonneg {TT : Submodule B (Derivation k B B)} {ρ : ℕ} (δ : Module.Basis (Fin ρ) B TT)
    (μ : AddValuation L (WithTop ℤ)) (θ : Derivation k L L) (c : Fin ρ → L)
    (hc : ∀ b : B, θ (algebraMap B L b) = ∑ j, c j * algebraMap B L ((δ j : Derivation k B B) b))
    (hμ : ∀ j, 0 ≤ μ (c j)) : InValuationRingSpan μ TT θ := by
  classical
  let D : Fin ρ → Derivation k L L := fun j => (δ j : Derivation k B B).localizationMap (nonZeroDivisors B)
  have hD : ∀ j b, D j (algebraMap B L b) = algebraMap B L ((δ j : Derivation k B B) b) := fun j b =>
    Derivation.localizationMap_algebraMap _ _ b
  refine ⟨ρ, c, D, hμ, fun j => ⟨(δ j : Derivation k B B), (δ j).2, fun b => hD j b⟩, ?_⟩
  have h := leibnizMaps_eq_of_localization_field (B := B) (nonZeroDivisors B) (RingHom.id L)
    (fun s hs => IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R := B) (K := L) hs) (⇑θ) (⇑(∑ j, c j • D j))
    (fun a b => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; rfl)
    (fun a b => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; rfl)
    (fun b => by
      rw [hc, derivation_sum_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [Derivation.smul_apply, smul_eq_mul, hD])
  exact Derivation.ext fun y => congrFun h y

end Coeffs

theorem derivation_mem_pow_of_mem_pow_succ {A : Type*} [CommRing A] {k : Type*} [CommRing k] [Algebra k A] (D : Derivation k A A)
    (I : Ideal A) (N : ℕ) : ∀ f ∈ I ^ (N + 1), D f ∈ I ^ N := by
  induction N with
  | zero => intro f _; simp
  | succ N ih =>
    intro f hf
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf (fun r hr s hs => ?_) (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine add_mem ?_ (Ideal.mul_mem_right _ _ hs)
    rw [pow_succ']
    exact Ideal.mul_mem_mul hr (ih s hs)

section Step2

theorem addValuation_le_derivation_of_dense {K : Type*} [Field K] {n ρ : ℕ} (μh : AddValuation (FormalMeromorphic K (Fin n)) (WithTop ℤ))
    (hμ0 : ∀ f, 0 ≤ μh (algebraMap (MvPowerSeries (Fin n) K) (FormalMeromorphic K (Fin n)) f))
    (hμ1 : ∀ f ∈ maximalIdeal (MvPowerSeries (Fin n) K),
      0 < μh (algebraMap (MvPowerSeries (Fin n) K) (FormalMeromorphic K (Fin n)) f))
    (δh : Fin ρ → Derivation K (MvPowerSeries (Fin n) K) (MvPowerSeries (Fin n) K)) (cc : Fin ρ → FormalMeromorphic K (Fin n))
    (A : Set (MvPowerSeries (Fin n) K))
    (hA : ∀ f N, ∃ g ∈ A, f - g ∈ maximalIdeal (MvPowerSeries (Fin n) K) ^ N)
    (hAθ : ∀ g ∈ A, μh (algebraMap _ (FormalMeromorphic K (Fin n)) g) ≤
      μh (∑ j, cc j * algebraMap _ (FormalMeromorphic K (Fin n)) (δh j g))) (f : MvPowerSeries (Fin n) K) :
    μh (algebraMap _ (FormalMeromorphic K (Fin n)) f) ≤ μh (∑ j, cc j * algebraMap _ (FormalMeromorphic K (Fin n)) (δh j f)) := by
  classical
  set alg := algebraMap (MvPowerSeries (Fin n) K) (FormalMeromorphic K (Fin n)) with halg
  have hinj : Function.Injective alg := IsFractionRing.injective _ _
  by_cases hf : f = 0
  · subst hf; simp
  obtain ⟨M, hM⟩ := WithTop.ne_top_iff_exists.1 (show μh (alg f) ≠ ⊤ by
    rw [Ne, AddValuation.top_iff, map_eq_zero_iff alg hinj]; exact hf)
  have hM0 : 0 ≤ M := by have := hμ0 f; rw [← hM] at this; exact_mod_cast this
  have hCj : ∀ j, ∃ C : ℤ, (C : WithTop ℤ) ≤ μh (cc j) := by
    intro j
    induction h : μh (cc j) using WithTop.recTopCoe with
    | top => exact ⟨0, le_top⟩
    | coe a => exact ⟨a, le_rfl⟩
  choose Cj hCj using hCj
  set C : ℤ := -(∑ j, |Cj j|) with hCdef
  have hC0 : C ≤ 0 := by
    rw [hCdef, neg_nonpos]; exact Finset.sum_nonneg fun j _ => abs_nonneg _
  have hC : ∀ j, (C : WithTop ℤ) ≤ μh (cc j) := by
    intro j
    refine le_trans (WithTop.coe_le_coe.2 ?_) (hCj j)
    have h1 : |Cj j| ≤ ∑ i, |Cj i| := Finset.single_le_sum (f := fun i => |Cj i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ j)
    have h2 := neg_abs_le (Cj j)
    rw [hCdef]; linarith
  set N : ℕ := (M - C + 2).toNat with hNdef
  have hN : (N : ℤ) = M - C + 2 := Int.toNat_of_nonneg (by omega)
  obtain ⟨g, hgA, hg⟩ := hA f (N - 1 + 1)
  set r := f - g with hrdef
  have hr : (((N - 1 + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ μh (alg r) :=
    valuation_ge_of_mem_maximalIdeal_pow alg μh hμ0 hμ1 _ r hg
  have hN1 : ((N - 1 + 1 : ℕ) : ℤ) = M - C + 2 := by
    have : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
    rw [this, hN]

  have hgM : μh (alg g) = (M : WithTop ℤ) := by
    have e : g = f + -r := by rw [hrdef]; ring
    have hr' := hr
    rw [hN1] at hr'
    have hlt : μh (alg f) < μh (alg (-r)) := by
      rw [map_neg, AddValuation.map_neg, ← hM]
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by omega)) hr'
    rw [e, map_add, AddValuation.map_add_eq_of_lt_left μh hlt, ← hM]

  have hrθ : (M : WithTop ℤ) ≤ μh (∑ j, cc j * alg (δh j r)) := by
    refine AddValuation.map_le_sum μh fun j _ => ?_
    rw [AddValuation.map_mul]
    have hd := valuation_ge_of_mem_maximalIdeal_pow alg μh hμ0 hμ1 (N - 1) _ (derivation_mem_pow_of_mem_pow_succ (δh j) _ (N - 1) r hg)
    refine le_trans ?_ (add_le_add (hC j) hd)
    rw [← WithTop.coe_add]
    refine WithTop.coe_le_coe.2 ?_
    have : ((N - 1 : ℕ) : ℤ) = M - C + 1 := by omega
    omega
  have hsplit : ∑ j, cc j * alg (δh j f) = ∑ j, cc j * alg (δh j g) + ∑ j, cc j * alg (δh j r) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : f = g + r := by rw [hrdef]; ring
    rw [e, map_add, map_add, _root_.mul_add]
  rw [hsplit, ← hM]
  refine le_trans (le_min ?_ hrθ) (AddValuation.map_add _ _ _)
  rw [← hgM]; exact hAθ g hgA

end Step2

section Main

theorem exists_chartMap_approx {k : Type*} [Field k] {O : Type*} [CommRing O] [Algebra k O] {n : ℕ}
    (ι : O →ₐ[k] MvPowerSeries (Fin n) k) (x : Fin n → O) (hx : ∀ i, ι (x i) = X i)
    (f : MvPowerSeries (Fin n) k) (N : ℕ) :
    ∃ z : O, f - ι z ∈ maximalIdeal (MvPowerSeries (Fin n) k) ^ N := by
  refine ⟨MvPolynomial.aeval x (MvPowerSeries.truncTotal N f), ?_⟩
  rw [MvPolynomial.comp_aeval_apply]
  simp only [hx]
  rw [CodimOne.Local.mvPolynomial_coe_eq_aeval_X]
  exact sub_truncTotal_mem_pow N f

end Main

section Assembly

theorem preservingDerivationsInValuationSpan_of_chart_izumiExtension {k B L : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing B] [IsDomain B] [Algebra k B]
    [Field L] [Algebra B L] [IsFractionRing B L] [Algebra k L] [IsScalarTower k B L]
    (p : Ideal B) [p.IsMaximal] (hreg : IsRegularLocalRing (Localization.AtPrime p))
    (TT : Submodule B (Derivation k B B)) [Module.Free B TT] [Module.Finite B TT] (hinv : IsInvolutive TT)
    (hSG : IsStronglyGood (Statement.localizeDerivationModule TT p)) (μ : AddValuation L (WithTop ℤ))
    {n : ℕ} (x : Fin n → Localization.AtPrime p) (ι : Localization.AtPrime p →ₐ[k] MvPowerSeries (Fin n) k)
    (hinj : Function.Injective ι) (hx : ∀ i, ι (x i) = MvPowerSeries.X i)
    (hspan : Ideal.span (Set.range x) = maximalIdeal (Localization.AtPrime p))
    (μh : AddValuation (FormalMeromorphic k (Fin n)) (WithTop ℤ))
    (hμ0 : ∀ f : MvPowerSeries (Fin n) k, 0 ≤ μh (algebraMap _ (FormalMeromorphic k (Fin n)) f))
    (hμ1 : ∀ f ∈ maximalIdeal (MvPowerSeries (Fin n) k), 0 < μh (algebraMap _ (FormalMeromorphic k (Fin n)) f))
    (hμB : ∀ b : B, μh (algebraMap _ (FormalMeromorphic k (Fin n)) (ι (algebraMap B (Localization.AtPrime p) b))) =
      μ (algebraMap B L b)) : PreservingDerivationsInValuationSpan μ TT := by
  intro θ hθspan hθΛ
  classical
  have : IsRegularLocalRing (Localization.AtPrime p) := hreg
  let δ : Module.Basis (Fin (Module.finrank B TT)) B TT := Module.finBasis B TT
  let δO : Fin (Module.finrank B TT) → Derivation k (Localization.AtPrime p) (Localization.AtPrime p) :=
    fun j => localizeDerivation p (δ j : Derivation k B B)
  have hSG' : IsStronglyGood (Submodule.span (Localization.AtPrime p) (Set.range δO)) := by
    rw [← localizeDerivationModule_eq_span_localizeDerivation p δ]; exact hSG
  obtain ⟨hTT', hbas', hSGh⟩ := isStronglyGood_span_taylorExtendDerivation ι x hinj hx hspan δO (linearIndependent_localizeDerivation p δ) (lie_localizeDerivation_mem_span p δ hinv) hSG'
  have hcomp : ∀ j z, taylorExtendDerivation ι x (δO j) (ι z) = ι (δO j z) := fun j z => taylorExtendDerivation_chartMap ι x hx hspan _ z

  have hBO : Function.Injective (algebraMap B (Localization.AtPrime p)) :=
    IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors p)
  let gB : B →+* FormalMeromorphic k (Fin n) := (algebraMap (MvPowerSeries (Fin n) k) (FormalMeromorphic k (Fin n))).comp
    (ι.toRingHom.comp (algebraMap B (Localization.AtPrime p)))
  have hgB : Function.Injective gB :=
    (IsFractionRing.injective (MvPowerSeries (Fin n) k) (FormalMeromorphic k (Fin n))).comp (hinj.comp hBO)
  let φ : L →+* FormalMeromorphic k (Fin n) := IsFractionRing.lift hgB
  have hφB : ∀ b, φ (algebraMap B L b) =
      algebraMap (MvPowerSeries (Fin n) k) (FormalMeromorphic k (Fin n)) (ι (algebraMap B (Localization.AtPrime p) b)) :=
    fun b => IsFractionRing.lift_algebraMap hgB b
  have hμφ : ∀ w : L, μh (φ w) = μ w := by
    intro w
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective B w
    have hs0 : algebraMap B L s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R := B) (K := L) hs
    set w := algebraMap B L a / algebraMap B L s with hw
    have e : w * algebraMap B L s = algebraMap B L a := div_mul_cancel₀ _ hs0
    have h1 : μh (φ w) + μ (algebraMap B L s) = μ w + μ (algebraMap B L s) := by
      calc μh (φ w) + μ (algebraMap B L s) = μh (φ w) + μh (φ (algebraMap B L s)) := by rw [hφB s, hμB s]
        _ = μh (φ (w * algebraMap B L s)) := by rw [map_mul, AddValuation.map_mul]
        _ = μ (algebraMap B L a) := by rw [e, hφB, hμB]
        _ = μ (w * algebraMap B L s) := by rw [e]
        _ = μ w + μ (algebraMap B L s) := AddValuation.map_mul _ _ _
    have hne : μ (algebraMap B L s) ≠ ⊤ := by rw [Ne, AddValuation.top_iff]; exact hs0
    exact WithTop.add_right_cancel hne h1
  have hunit : ∀ s : p.primeCompl, IsUnit (algebraMap B L s) := fun s =>
    isUnit_iff_ne_zero.2 (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R := B) (K := L)
      (Ideal.primeCompl_le_nonZeroDivisors p s.2))
  let ψ : Localization.AtPrime p →+* L := IsLocalization.lift (M := p.primeCompl) (g := algebraMap B L) hunit
  have hψB : ∀ b, ψ (algebraMap B (Localization.AtPrime p) b) = algebraMap B L b := fun b =>
    IsLocalization.lift_eq hunit b
  have hφψ : ∀ z, φ (ψ z) = algebraMap (MvPowerSeries (Fin n) k) (FormalMeromorphic k (Fin n)) (ι z) := by
    intro z
    have := IsLocalization.ringHom_ext p.primeCompl (j := φ.comp ψ)
      (k := (algebraMap (MvPowerSeries (Fin n) k) (FormalMeromorphic k (Fin n))).comp ι.toRingHom) (by
        ext b; simp only [RingHom.comp_apply, hψB, hφB]; rfl)
    exact congrArg (fun F : Localization.AtPrime p →+* FormalMeromorphic k (Fin n) => F z) this

  obtain ⟨c, hc⟩ := exists_coeffs_of_mem_span_fractionFieldExtensions δ θ hθspan
  let cc : Fin (Module.finrank B TT) → FormalMeromorphic k (Fin n) := fun j => φ (c j)
  let hh : Localization.AtPrime p →+* FormalMeromorphic k (Fin n) :=
    (algebraMap (MvPowerSeries (Fin n) k) (FormalMeromorphic k (Fin n))).comp ι.toRingHom
  have hkey : ∀ z, ∑ j, cc j * algebraMap _ (FormalMeromorphic k (Fin n)) (ι (δO j z)) = φ (θ (ψ z)) := by
    have := leibnizMaps_eq_of_localization_field (B := B) p.primeCompl hh
      (fun s hs => by
        show gB s ≠ 0
        rw [Ne, map_eq_zero_iff gB hgB]
        exact fun h0 => hs (h0 ▸ p.zero_mem))
      (fun z => ∑ j, cc j * algebraMap _ (FormalMeromorphic k (Fin n)) (ι (δO j z))) (fun z => φ (θ (ψ z)))
      (fun a b => by
        simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, _root_.mul_add, Finset.sum_add_distrib,
          Finset.mul_sum, hh, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring)
      (fun a b => by
        simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hφψ, hh, RingHom.comp_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe])
      (fun b => by
        simp only [hψB, hc, map_sum, map_mul, hφB, δO, localizeDerivation_algebraMap, cc])
    exact fun z => congrFun this z

  have hθ' : ∀ f : MvPowerSeries (Fin n) k,
      μh (algebraMap _ (FormalMeromorphic k (Fin n)) f) ≤
        μh (∑ j, cc j * fractionRingDerivation (taylorExtendDerivation ι x (δO j)) (algebraMap _ (FormalMeromorphic k (Fin n)) f)) := by
    intro f
    simp only [fractionRingDerivation_algebraMap]
    refine addValuation_le_derivation_of_dense μh hμ0 hμ1 (fun j => taylorExtendDerivation ι x (δO j)) cc (Set.range ι) (fun f N => ?_) ?_ f
    · obtain ⟨z, hz⟩ := exists_chartMap_approx ι x hx f N
      exact ⟨ι z, ⟨z, rfl⟩, hz⟩
    · rintro _ ⟨z, rfl⟩
      simp only [hcomp, hkey]
      rw [hμφ, ← hφψ, hμφ]
      exact hθΛ (ψ z)
  have hcc := valuation_coeffs_nonneg_powerSeries.{u, 0} k (Fin n) ∅ _ _ hTT' hSGh _ hbas' μh hμ0 hμ1 cc hθ'
  exact inValuationRingSpan_of_coeffs_nonneg δ μ θ c hc fun j => by rw [← hμφ]; exact hcc j

theorem preservingDerivationsInValuationSpan_of_cohenChartExists_izumiExtensionExists (hC : CohenChartExists.{u}) (hI : IzumiExtensionExists.{u}) : StronglyGoodImpliesValuationSpan.{u} := by
  intro k _ _ _ B _ _ _ _ L _ _ _ _ _ p _ hreg TT hfree hfin hinv hSG μ hdiv hcen
  obtain ⟨n, x, ι, hinj, hx, hspan⟩ := hC k B p hreg
  obtain ⟨μh, hμ0, hμ1, hμB⟩ := hI k B L p hreg n x ι hinj hx hspan μ hdiv hcen
  exact preservingDerivationsInValuationSpan_of_chart_izumiExtension p hreg TT hinv hSG μ x ι hinj hx hspan μh hμ0 hμ1 hμB

end Assembly

end Foliation.AllRanks.Local.GoodLocus

namespace Foliation.AllRanks.Local.GoodLocus

theorem preservingDerivationsInValuationSpan_of_isStronglyGood_of_cohenChartExists_izumiExtensionExists (hC : CohenChartExists.{u}) (hI : IzumiExtensionExists.{u}) :
    StronglyGoodImpliesValuationSpan.{u} :=
  preservingDerivationsInValuationSpan_of_cohenChartExists_izumiExtensionExists hC hI

end Foliation.AllRanks.Local.GoodLocus
