import Mathlib
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullPresentation
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.AdditiveLawExpansion
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeAdjoinTranscendental
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.TaylorCoeffBound
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChart.CoefficientSubring

section
variable {σ : Type*} {R : Type*} [CommRing R] (m : MonomialOrder σ)

theorem coeff_add_mul_eq_of_coeff_lt_eq_zero {a b : σ →₀ ℕ} {F H : MvPowerSeries σ R}
    (hF : ∀ δ, m.toSyn δ < m.toSyn a → coeff δ F = 0) (hH : ∀ δ, m.toSyn δ < m.toSyn b → coeff δ H = 0) :
    (∀ δ, m.toSyn δ < m.toSyn (a + b) → coeff δ (F * H) = 0) ∧
      coeff (a + b) (F * H) = coeff a F * coeff b H := by
  classical
  constructor
  · intro δ hδ
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : m.toSyn x.1 < m.toSyn a
    · rw [hF _ h1, zero_mul]
    by_cases h2 : m.toSyn x.2 < m.toSyn b
    · rw [hH _ h2, mul_zero]
    exfalso
    push Not at h1 h2
    have : m.toSyn (a + b) ≤ m.toSyn δ := by
      rw [← hx, map_add, map_add]; exact add_le_add h1 h2
    exact absurd hδ (not_lt.2 this)
  · rw [coeff_mul, Finset.sum_eq_single (a, b)]
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases h1 : m.toSyn x.1 < m.toSyn a
      · rw [hF _ h1, zero_mul]
      by_cases h2 : m.toSyn x.2 < m.toSyn b
      · rw [hH _ h2, mul_zero]
      exfalso
      push Not at h1 h2
      apply hne
      have e : m.toSyn x.1 + m.toSyn x.2 = m.toSyn a + m.toSyn b := by
        rw [← map_add, ← map_add, hx]
      have e1 : m.toSyn x.1 = m.toSyn a := by
        rcases h1.lt_or_eq with h | h
        · exfalso
          have : m.toSyn a + m.toSyn b < m.toSyn x.1 + m.toSyn x.2 := add_lt_add_of_lt_of_le h h2
          rw [e] at this; exact lt_irrefl _ this
        · exact h.symm
      have e2 : m.toSyn x.2 = m.toSyn b := by
        rw [e1] at e; exact add_left_cancel e
      exact Prod.ext (m.toSyn.injective e1) (m.toSyn.injective e2)
    · intro h; simp at h

theorem coeff_nsmul_pow_eq_of_coeff_lt_eq_zero {a : σ →₀ ℕ} {G : MvPowerSeries σ R}
    (hG : ∀ δ, m.toSyn δ < m.toSyn a → coeff δ G = 0) (n : ℕ) :
    (∀ δ, m.toSyn δ < m.toSyn (n • a) → coeff δ (G ^ n) = 0) ∧ coeff (n • a) (G ^ n) = coeff a G ^ n := by
  induction n with
  | zero =>
    refine ⟨fun δ hδ => ?_, ?_⟩
    · exfalso; rw [zero_smul, map_zero] at hδ; exact not_lt.2 (m.zero_le _) hδ
    · simp
  | succ n ih =>
    have h := coeff_add_mul_eq_of_coeff_lt_eq_zero m ih.1 hG
    rw [succ_nsmul, pow_succ]
    exact ⟨h.1, by rw [h.2, ih.2, pow_succ]⟩

end

def coeffSubring {σ L : Type*} [CommRing L] (T : Subring L) : Subring (MvPowerSeries σ L) where
  carrier := {F | ∀ δ, coeff δ F ∈ T}
  mul_mem' := fun {F H} hF hH δ => by
    classical
    rw [coeff_mul]; exact T.sum_mem fun x _ => T.mul_mem (hF _) (hH _)
  one_mem' := fun δ => by
    classical
    rw [coeff_one]; split_ifs
    · exact T.one_mem
    · exact T.zero_mem
  add_mem' := fun hF hH δ => by rw [map_add]; exact T.add_mem (hF δ) (hH δ)
  zero_mem' := fun δ => by rw [map_zero]; exact T.zero_mem
  neg_mem' := fun hF δ => by rw [map_neg]; exact T.neg_mem (hF δ)

section
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

theorem exists_ne_zero_mul_pow_mem_of_isIntegral (S : Subalgebra k L) (hfrac : ∀ x : L, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b)
    {x : L} (hx : IsIntegral S x) : ∃ d ∈ S, d ≠ 0 ∧ ∀ n : ℕ, d * x ^ n ∈ S := by
  classical
  obtain ⟨T, hT⟩ := hx.fg_adjoin_singleton
  choose a ha b hb hb0 hab using hfrac
  refine ⟨∏ t ∈ T, b t, S.prod_mem fun t _ => hb t, Finset.prod_ne_zero_iff.2 fun t _ => hb0 t, fun n => ?_⟩
  have hgen : ∀ t ∈ T, (∏ t ∈ T, b t) * t ∈ S := by
    intro t ht
    rw [← Finset.mul_prod_erase T b ht]
    have e : t * b t = a t := (eq_div_iff (hb0 t)).1 (hab t)
    have : b t * (∏ x ∈ T.erase t, b x) * t = (∏ x ∈ T.erase t, b x) * a t := by
      rw [← e]; ring
    rw [this]
    exact S.mul_mem (S.prod_mem fun x _ => hb x) (ha t)
  have hx' : x ^ n ∈ Submodule.span S (T : Set L) := by
    rw [hT, Subalgebra.mem_toSubmodule]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton x)) n
  let Q : Submodule S L :=
    { carrier := {y | (∏ t ∈ T, b t) * y ∈ S}
      add_mem' := fun {y z} hy hz => by
        simp only [Set.mem_setOf_eq, mul_add] at *; exact S.add_mem hy hz
      zero_mem' := by simp only [Set.mem_setOf_eq, mul_zero]; exact S.zero_mem
      smul_mem' := fun c y hy => by
        simp only [Set.mem_setOf_eq] at *
        rw [Algebra.smul_def, mul_left_comm]; exact S.mul_mem c.2 hy }
  have hle : Submodule.span S (T : Set L) ≤ Q := Submodule.span_le.2 fun t ht => hgen t ht
  exact hle hx'

variable {σ : Type*} [LinearOrder σ] [WellFoundedGT σ] [Fintype σ]

theorem finite_setOf_degLex_lt (β : σ →₀ ℕ) :
    {δ : σ →₀ ℕ | (MonomialOrder.degLex (σ := σ)).toSyn δ < MonomialOrder.degLex.toSyn β}.Finite := by
  classical
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun _ => β.degree)).subset fun δ hδ => ?_
  have hd : δ.degree ≤ β.degree := by
    have h := (Finsupp.DegLex.lt_iff).1 hδ
    rcases h with h | h
    · exact h.le
    · exact h.1.le
  rw [Set.mem_Iic, Finsupp.le_def]
  intro s
  rw [Finsupp.coe_equivFunOnFinite_symm]
  exact (Finsupp.le_degree s δ).trans hd

theorem isIntegral_coeff_of_isIntegral (S : Subalgebra k L) [IsNoetherianRing S]
    (hfrac : ∀ x : L, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b)
    (φ : L →+* MvPowerSeries σ L) (h0 : ∀ f, constantCoeff (φ f) = f)
    (hkeep : ∀ f ∈ S, ∀ β, coeff β (φ f) ∈ S) {x : L} (hx : IsIntegral S x) :
    ∀ β, IsIntegral S (coeff β (φ x)) := by
  classical
  obtain ⟨d, hdS, hd0, hdx⟩ := exists_ne_zero_mul_pow_mem_of_isIntegral S hfrac hx
  set m : MonomialOrder σ := MonomialOrder.degLex with hm
  suffices H : ∀ s : m.syn, ∀ β, m.toSyn β = s → IsIntegral S (coeff β (φ x)) from fun β => H _ β rfl
  intro s
  induction s using WellFoundedLT.induction with
  | _ s ih =>
  intro β hβ
  subst hβ
  set g := coeff β (φ x) with hg
  let B : Set L := (fun δ => coeff δ (φ x)) '' {δ | m.toSyn δ < m.toSyn β}
  have hBfin : B.Finite := (finite_setOf_degLex_lt β).image _
  have hBint : ∀ y ∈ B, IsIntegral S y := by
    rintro y ⟨δ, hδ, rfl⟩
    exact ih _ hδ δ rfl
  let S' : Subalgebra S L := Algebra.adjoin S B
  have hS'fg : (Subalgebra.toSubmodule S').FG := fg_adjoin_of_finite hBfin hBint
  have hSS' : ∀ c ∈ S, c ∈ S' := fun c hc => S'.algebraMap_mem (⟨c, hc⟩ : S)
  let G : MvPowerSeries σ L := fun δ => if m.toSyn δ < m.toSyn β then 0 else coeff δ (φ x)
  have hGc : ∀ δ, coeff δ G = if m.toSyn δ < m.toSyn β then 0 else coeff δ (φ x) := fun δ => rfl
  have hP : φ x - G ∈ coeffSubring (σ := σ) S'.toSubring := by
    intro δ
    rw [map_sub, hGc]
    split_ifs with h
    · rw [sub_zero]; exact Algebra.subset_adjoin ⟨δ, h, rfl⟩
    · rw [sub_self]; exact S'.zero_mem
  have hpow : ∀ n : ℕ, φ d * G ^ n ∈ coeffSubring (σ := σ) S'.toSubring := by
    intro n
    have e : G = φ x + -(φ x - G) := by ring
    rw [e, add_pow, Finset.mul_sum]
    refine Subring.sum_mem _ fun i _ => ?_
    have e2 : φ d * (φ x ^ i * (-(φ x - G)) ^ (n - i) * (n.choose i : MvPowerSeries σ L)) =
        φ (d * x ^ i) * (-(φ x - G)) ^ (n - i) * (n.choose i : MvPowerSeries σ L) := by
      rw [map_mul, map_pow]; ring
    rw [e2]
    refine Subring.mul_mem _ (Subring.mul_mem _ ?_ (Subring.pow_mem _ (Subring.neg_mem _ hP) _))
      (natCast_mem _ _)
    intro δ
    exact hSS' _ (hkeep _ (hdx i) δ)
  have hdg : ∀ n : ℕ, d * g ^ n ∈ S' := by
    intro n
    have hG : ∀ δ, m.toSyn δ < m.toSyn β → coeff δ G = 0 := fun δ h => by rw [hGc, if_pos h]
    have hGβ : coeff β G = g := by rw [hGc, if_neg (lt_irrefl _)]
    have h1 := coeff_nsmul_pow_eq_of_coeff_lt_eq_zero m hG n
    have hd' : ∀ δ, m.toSyn δ < m.toSyn 0 → coeff δ (φ d) = 0 := fun δ h => by
      rw [map_zero] at h; exact absurd h (not_lt.2 (m.zero_le _))
    have h2 := (coeff_add_mul_eq_of_coeff_lt_eq_zero m hd' h1.1).2
    rw [zero_add, h1.2, hGβ, coeff_zero_eq_constantCoeff_apply, h0] at h2
    rw [← h2]
    exact hpow n (n • β)
  let M' : Submodule S L := (Subalgebra.toSubmodule S').map (LinearMap.mulLeft S d⁻¹)
  have hM'fg : M'.FG := hS'fg.map _
  have : IsNoetherian S M' := isNoetherian_of_fg_of_noetherian M' hM'fg
  have hle : Subalgebra.toSubmodule (Algebra.adjoin S {g}) ≤ M' := by
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro y hy
    obtain ⟨n, rfl⟩ := Submonoid.mem_closure_singleton.1 hy
    exact ⟨d * g ^ n, hdg n, by simp [LinearMap.mulLeft_apply, hd0]⟩
  have : IsNoetherian S (Subalgebra.toSubmodule (Algebra.adjoin S {g})) := isNoetherian_of_le hle
  exact isIntegral_of_submodule_noetherian _ this g (Algebra.subset_adjoin rfl)

end
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChart.CoefficientSubring

open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChart.PowerSeriesRescaling
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChart.CoefficientSubring
universe u

noncomputable def rescaleConst {σ R : Type*} [CommRing R] (c : R) : MvPowerSeries σ R →+* MvPowerSeries σ R :=
  MvPowerSeries.rescale (fun _ => c)

theorem coeff_rescaleConst {σ R : Type*} [CommRing R] (c : R) (F : MvPowerSeries σ R) (β : σ →₀ ℕ) :
    coeff β (rescaleConst c F) = c ^ β.degree * coeff β F := by
  rw [rescaleConst, coeff_rescale, Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

theorem rescaleConst_C {σ R : Type*} [CommRing R] (c a : R) : rescaleConst c (C a : MvPowerSeries σ R) = C a := by
  classical
  ext β
  rw [coeff_rescaleConst, coeff_C]
  split_ifs with h
  · rw [h, map_zero, pow_zero, one_mul]
  · rw [mul_zero]

theorem rescaleConst_X {σ R : Type*} [CommRing R] (c : R) (i : σ) : rescaleConst c (X i : MvPowerSeries σ R) = C c * X i := by
  classical
  ext β
  rw [coeff_rescaleConst, coeff_C_mul, coeff_X]
  split_ifs with h
  · rw [h, Finsupp.degree_single, pow_one, mul_one]
  · rw [mul_zero, mul_zero]

theorem constantCoeff_rescaleConst {σ R : Type*} [CommRing R] (c : R) (F : MvPowerSeries σ R) :
    constantCoeff (rescaleConst c F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescaleConst, map_zero, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply]

theorem exists_ringHom_mvPowerSeries_of_isPBasis (p : ℕ) [hp : Fact p.Prime] {R : Type u} [CommRing R] [CharP R p] {ι : Type} [Fintype ι]
    [DecidableEq ι] {σ : Type} (t : ι → R) (ht : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t) (v : ι → MvPowerSeries σ R)
    (hv : ∀ i, constantCoeff (v i) = t i) :
    ∃ T : R →+* MvPowerSeries σ R, (∀ i, T (t i) = v i) ∧ ∀ g, constantCoeff (T g) = g := by
  have : CharP (MvPowerSeries σ R) p :=
    charP_of_injective_algebraMap (R := R) (MvPowerSeries.C_injective (σ := σ) (R := R)) p
  let J : ℕ → Ideal (MvPowerSeries σ R) := fun k => Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.orderGeIdeal σ R (p ^ k)
  have hmem : ∀ k f, f ∈ J k ↔ ((p ^ k : ℕ) : ℕ∞) ≤ f.order := fun _ _ => Iff.rfl
  have hJp : ∀ k, ∀ x ∈ J k, x ^ p ∈ J (k+1) := by
    intro k x hx; rw [hmem] at hx ⊢
    refine le_trans ?_ (MvPowerSeries.le_order_pow p)
    calc ((p ^ (k+1) : ℕ) : ℕ∞) = p • ((p ^ k : ℕ) : ℕ∞) := by rw [nsmul_eq_mul]; push_cast; ring
      _ ≤ p • x.order := nsmul_le_nsmul_right hx p
  have hJle : ∀ k, J (k+1) ≤ J k := fun k x hx => (hmem _ _).mpr
    (le_trans (by exact_mod_cast Nat.pow_le_pow_right hp.out.pos k.le_succ) ((hmem _ _).mp hx))
  have haus : ∀ x, (∀ k, x ∈ J k) → x = 0 := by
    intro x hx
    rw [← MvPowerSeries.order_eq_top_iff]
    by_contra hne
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    have h1 := hx n; rw [hmem, ← hn] at h1
    have h2 : p ^ n ≤ n := by exact_mod_cast h1
    have h3 := Nat.lt_pow_self hp.out.one_lt (n := n)
    omega
  have hJ0 : ∀ f, f ∈ J 0 ↔ MvPowerSeries.constantCoeff f = 0 := by
    intro f; rw [hmem]; simpa using MvPowerSeries.one_le_order_iff_constCoeff_eq_zero
  have cpl : ∀ f : ℕ → MvPowerSeries σ R, (∀ k, f (k+1) - f k ∈ J k) → ∃ L, ∀ k, L - f k ∈ J k := by
    intro f hf
    have hc := fun {m n : ℕ} (h : m ≤ n) => Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.sub_mem_of_le_of_forall_succ_sub_mem J hJle f hf h
    let L : MvPowerSeries σ R := fun d => MvPowerSeries.coeff d (f d.degree)
    refine ⟨L, fun k => ?_⟩
    rw [hmem]
    refine MvPowerSeries.le_order fun d hd => ?_
    rw [map_sub, sub_eq_zero]
    show MvPowerSeries.coeff d (f d.degree) = MvPowerSeries.coeff d (f k)
    have hd' : d.degree < p ^ k := by exact_mod_cast hd
    have hm : d.degree < p ^ (min d.degree k) := by
      rcases le_total d.degree k with h | h
      · rw [min_eq_left h]; exact Nat.lt_pow_self hp.out.one_lt
      · rw [min_eq_right h]; exact hd'
    have e1 := MvPowerSeries.coeff_of_lt_order (d := d)
      (lt_of_lt_of_le (by exact_mod_cast hm) ((hmem _ _).mp (hc (min_le_left d.degree k))))
    have e2 := MvPowerSeries.coeff_of_lt_order (d := d)
      (lt_of_lt_of_le (by exact_mod_cast hm) ((hmem _ _).mp (hc (min_le_right d.degree k))))
    rw [map_sub, sub_eq_zero] at e1 e2
    rw [e1, e2]
  let ψ₀ : R →+* MvPowerSeries σ R ⧸ J 0 := (Ideal.Quotient.mk (J 0)).comp (algebraMap R (MvPowerSeries σ R))
  have hψ₀ : ∀ i, ψ₀ (t i) = Ideal.Quotient.mk _ (v i) := by
    intro i; rw [RingHom.comp_apply, Ideal.Quotient.eq, hJ0, map_sub, hv, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, constantCoeff_C, sub_self]
  obtain ⟨T, hT0, hTt⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.exists_ringHom_lift_of_filtration ht J hJp hJle haus cpl v ψ₀ hψ₀
  have hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g := by
    intro g
    have := congrArg (fun h : R →+* MvPowerSeries σ R ⧸ J 0 => h g) hT0
    simp only [RingHom.comp_apply, ψ₀] at this
    have h' := (hJ0 _).mp (Ideal.Quotient.eq.mp this)
    rw [map_sub, sub_eq_zero] at h'
    rw [h', MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C, Algebra.algebraMap_self,
      RingHom.id_apply]
  exact ⟨T, hTt, hTc⟩

theorem mem_coeffSubring_of_mul_eq {σ L : Type*} [CommRing L] (T : Subring L) {F U W : MvPowerSeries σ L}
    (hU : U ∈ coeffSubring T) (hU0 : constantCoeff U = 1) (hW : W ∈ coeffSubring T) (h : F * U = W) :
    F ∈ coeffSubring T := by
  let U' : MvPowerSeries σ T := fun β => ⟨coeff β U, hU β⟩
  have hU'0 : constantCoeff U' = 1 := by
    apply Subtype.ext
    show coeff 0 U = 1
    rw [coeff_zero_eq_constantCoeff_apply, hU0]
  have hunit : IsUnit U' := MvPowerSeries.isUnit_iff_constantCoeff.2 (by rw [hU'0]; exact isUnit_one)
  obtain ⟨V', hV'⟩ : ∃ V' : MvPowerSeries σ T, U' * V' = 1 := ⟨((hunit.unit⁻¹ : (MvPowerSeries σ T)ˣ) : MvPowerSeries σ T), hunit.mul_val_inv⟩
  have hmapU : MvPowerSeries.map T.subtype U' = U := by
    ext β; rw [coeff_map]; rfl
  have hV : MvPowerSeries.map T.subtype V' ∈ coeffSubring T := fun β => by
    rw [coeff_map]; exact (coeff β V').2
  have e : F = W * MvPowerSeries.map T.subtype V' := by
    rw [← h, mul_assoc, ← hmapU, ← map_mul, hV', map_one, mul_one]
  rw [e]; exact (coeffSubring T).mul_mem hW hV

theorem C_mem_coeffSubring {σ L : Type*} [CommRing L] (T : Subring L) {a : L} (ha : a ∈ T) :
    (C a : MvPowerSeries σ L) ∈ coeffSubring T := fun β => by
  classical
  rw [coeff_C]; split_ifs
  · exact ha
  · exact T.zero_mem

theorem mem_normalization_iff {k L : Type u} [Field k] [Field L] [Algebra k L] (S : Subalgebra k L) (x : L) :
    x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization S ↔ IsIntegral S x := by
  constructor
  · intro hx
    have : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization S ≤ (integralClosure S L).restrictScalars k :=
      Algebra.adjoin_le fun y hy => (mem_integralClosure_iff _ _).2 hy
    exact (mem_integralClosure_iff _ _).1 (this hx)
  · intro hx; exact Algebra.subset_adjoin hx

theorem exists_degree_eq_succ_of_ne_zero {σ : Type*} {β : σ →₀ ℕ} (h : β ≠ 0) : ∃ b, β.degree = b + 1 :=
  Nat.exists_eq_succ_of_ne_zero ((Finsupp.degree_eq_zero_iff β).not.2 h)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChart.PowerSeriesRescaling

open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChart.AdaptedLocalPresentation
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChart.CoefficientSubring Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChart.PowerSeriesRescaling
universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem exists_localPresentation_isAdaptedToChart_normalization (p : ℕ) [Fact p.Prime] [CharP L p] {D : ℕ} (t : Fin D → L) (lam : L)
    (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Fin.snoc t lam : Fin (D + 1) → L))
    (O₃ : Subalgebra k L) [IsNoetherianRing O₃]
    (hfrac : ∀ x : L, ∃ a ∈ O₃, ∃ b ∈ O₃, b ≠ 0 ∧ x = a / b)
    (Aset Q : Set L) (j ϖ : L) (M N₁ : ℕ)
    (hO₃ : O₃ = Algebra.adjoin k (Aset ∪ Q ∪ {lam, lam / (j ^ 2 * ϖ ^ M), ϖ ^ N₁ / lam}))
    (hjA : j ∈ Aset) (hϖA : ϖ ∈ Aset) (hj0 : j ≠ 0) (hϖ0 : ϖ ≠ 0) (hlam0 : lam ≠ 0) (hM : 2 ≤ M)
    (hk : ∀ c : k, algebraMap k L c ∈ Aset) (hQ : ∀ x ∈ Q, ∃ y ∈ Aset, x = y / j)
    (hNKb : ∀ T : L →+* MvPowerSeries (Fin D) L, (∀ f, constantCoeff (T f) = f) →
      (∀ i, T (t i) = C (t i) + X i) → T lam = C lam →
      ∀ f ∈ Aset, ∀ β : Fin D →₀ ℕ, β ≠ 0 → j ^ (β.degree - 1) * coeff β (T f) ∈ O₃) :
    ∃ pr : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation k L, pr.T = lam ∧ (∀ i, pr.ε i = false) ∧
      (∃ h : pr.N = D, ∀ i, pr.τ (t i) = C (t i) + C lam * X (Fin.cast h.symm i)) ∧
      pr.IsGroupLaw ∧ pr.IsAdaptedToChart (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization O₃) := by
  classical
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 2 := ⟨M - 2, by omega⟩
  have memA : ∀ x ∈ Aset, x ∈ O₃ := fun x hx => by
    rw [hO₃]; exact Algebra.subset_adjoin (Or.inl (Or.inl hx))
  have memQ : ∀ x ∈ Q, x ∈ O₃ := fun x hx => by
    rw [hO₃]; exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
  have memL : lam ∈ O₃ := by
    rw [hO₃]; exact Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _))
  have memR : lam / (j ^ 2 * ϖ ^ (M' + 2)) ∈ O₃ := by
    rw [hO₃]; exact Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have memW : ϖ ^ N₁ / lam ∈ O₃ := by
    rw [hO₃]; exact Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  have hjO := memA j hjA
  have hϖO := memA ϖ hϖA
  have hρO : lam / (j * ϖ) ∈ O₃ := by
    have e : lam / (j * ϖ) = lam / (j ^ 2 * ϖ ^ (M' + 2)) * j * ϖ ^ (M' + 1) := by
      field_simp; ring
    rw [e]; exact O₃.mul_mem (O₃.mul_mem memR hjO) (O₃.pow_mem hϖO _)
  have hrϖ : lam / (j ^ 2 * ϖ ^ (M' + 2)) * ϖ ^ M' ∈ O₃ := O₃.mul_mem memR (O₃.pow_mem hϖO _)
  have hρ2 : (lam / (j * ϖ)) ^ 2 = lam * (lam / (j ^ 2 * ϖ ^ (M' + 2)) * ϖ ^ M') := by
    field_simp; ring
  have hljO : lam / j ∈ O₃ := by
    have e : lam / j = lam / (j ^ 2 * ϖ ^ (M' + 2)) * j * ϖ ^ (M' + 2) := by field_simp
    rw [e]; exact O₃.mul_mem (O₃.mul_mem memR hjO) (O₃.pow_mem hϖO _)
  have htB : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (Fin.snoc t lam : Fin (D + 1) → L) := ht
  obtain ⟨T, hTv, hT0⟩ := exists_ringHom_mvPowerSeries_of_isPBasis p _ htB
    (Fin.snoc (fun i => C (t i) + X i) (C lam) : Fin (D + 1) → MvPowerSeries (Fin D) L) (by
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last, constantCoeff_C]
      · simp only [Fin.snoc_castSucc, map_add, constantCoeff_C, constantCoeff_X, add_zero])
  have hTt : ∀ i, T (t i) = C (t i) + X i := fun i => by
    have := hTv (Fin.castSucc i); simpa only [Fin.snoc_castSucc] using this
  have hTl : T lam = C lam := by
    have := hTv (Fin.last D); simpa only [Fin.snoc_last] using this
  have hB := hNKb T hT0 hTt hTl
  let N1 : L →+* MvPowerSeries (Fin D) L := (rescaleConst (j * ϖ)).comp T
  let Nl : L →+* MvPowerSeries (Fin D) L := (rescaleConst lam).comp T
  have cN1 : ∀ f β, coeff β (N1 f) = (j * ϖ) ^ β.degree * coeff β (T f) := fun f β => coeff_rescaleConst _ _ _
  have cNl : ∀ f β, coeff β (Nl f) = lam ^ β.degree * coeff β (T f) := fun f β => coeff_rescaleConst _ _ _
  have cNlN1 : ∀ f β, coeff β (Nl f) = (lam / (j * ϖ)) ^ β.degree * coeff β (N1 f) := by
    intro f β; rw [cNl, cN1, ← mul_assoc, ← mul_pow]; congr 2; field_simp
  have N10 : ∀ f, constantCoeff (N1 f) = f := fun f => by
    show constantCoeff (rescaleConst _ (T f)) = f; rw [constantCoeff_rescaleConst, hT0]
  have Nl0 : ∀ f, constantCoeff (Nl f) = f := fun f => by
    show constantCoeff (rescaleConst _ (T f)) = f; rw [constantCoeff_rescaleConst, hT0]
  have N1l : N1 lam = C lam := by show rescaleConst _ (T lam) = _; rw [hTl, rescaleConst_C]
  have Nll : Nl lam = C lam := by show rescaleConst _ (T lam) = _; rw [hTl, rescaleConst_C]
  have Nlt : ∀ i, Nl (t i) = C (t i) + C lam * X i := fun i => by
    show rescaleConst _ (T (t i)) = _; rw [hTt, map_add, rescaleConst_C, rescaleConst_X]
  have keepA : ∀ f ∈ Aset, N1 f ∈ coeffSubring (σ := Fin D) O₃.toSubring := by
    intro f hf β
    by_cases hβ : β = 0
    · rw [hβ, coeff_zero_eq_constantCoeff_apply, N10]; exact memA f hf
    · obtain ⟨b, hb⟩ := exists_degree_eq_succ_of_ne_zero hβ
      have h1 := hB f hf β hβ
      rw [hb, Nat.add_sub_cancel] at h1
      rw [cN1, hb]
      have e : (j * ϖ) ^ (b + 1) * coeff β (T f) = j * ϖ ^ (b + 1) * (j ^ b * coeff β (T f)) := by ring
      rw [e]; exact O₃.mul_mem (O₃.mul_mem hjO (O₃.pow_mem hϖO _)) h1
  have Uj : C j⁻¹ * N1 j ∈ coeffSubring (σ := Fin D) O₃.toSubring := by
    intro β
    rw [coeff_C_mul]
    by_cases hβ : β = 0
    · rw [hβ, coeff_zero_eq_constantCoeff_apply, N10, inv_mul_cancel₀ hj0]; exact O₃.one_mem
    · obtain ⟨b, hb⟩ := exists_degree_eq_succ_of_ne_zero hβ
      have h1 := hB j hjA β hβ
      rw [hb, Nat.add_sub_cancel] at h1
      rw [cN1, hb]
      have e : j⁻¹ * ((j * ϖ) ^ (b + 1) * coeff β (T j)) = ϖ ^ (b + 1) * (j ^ b * coeff β (T j)) := by
        field_simp; ring
      rw [e]; exact O₃.mul_mem (O₃.pow_mem hϖO _) h1
  have Uj0 : constantCoeff (C j⁻¹ * N1 j) = 1 := by
    rw [map_mul, constantCoeff_C, N10, inv_mul_cancel₀ hj0]
  have Uϖ : C ϖ⁻¹ * N1 ϖ ∈ coeffSubring (σ := Fin D) O₃.toSubring := by
    intro β
    rw [coeff_C_mul]
    by_cases hβ : β = 0
    · rw [hβ, coeff_zero_eq_constantCoeff_apply, N10, inv_mul_cancel₀ hϖ0]; exact O₃.one_mem
    · obtain ⟨b, hb⟩ := exists_degree_eq_succ_of_ne_zero hβ
      have h1 := hB ϖ hϖA β hβ
      rw [hb, Nat.add_sub_cancel] at h1
      rw [cN1, hb]
      have e : ϖ⁻¹ * ((j * ϖ) ^ (b + 1) * coeff β (T ϖ)) = j * ϖ ^ b * (j ^ b * coeff β (T ϖ)) := by
        field_simp; ring
      rw [e]; exact O₃.mul_mem (O₃.mul_mem hjO (O₃.pow_mem hϖO _)) h1
  have Uϖ0 : constantCoeff (C ϖ⁻¹ * N1 ϖ) = 1 := by
    rw [map_mul, constantCoeff_C, N10, inv_mul_cancel₀ hϖ0]
  have keepQ : ∀ x ∈ Q, N1 x ∈ coeffSubring (σ := Fin D) O₃.toSubring := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hQ x hx
    refine mem_coeffSubring_of_mul_eq _ Uj Uj0 (W := C j⁻¹ * N1 y) ?_ ?_
    · intro β
      rw [coeff_C_mul]
      by_cases hβ : β = 0
      · rw [hβ, coeff_zero_eq_constantCoeff_apply, N10, ← div_eq_inv_mul]; exact memQ _ hx
      · obtain ⟨b, hb⟩ := exists_degree_eq_succ_of_ne_zero hβ
        have h1 := hB y hy β hβ
        rw [hb, Nat.add_sub_cancel] at h1
        rw [cN1, hb]
        have e : j⁻¹ * ((j * ϖ) ^ (b + 1) * coeff β (T y)) = ϖ ^ (b + 1) * (j ^ b * coeff β (T y)) := by
          field_simp; ring
        rw [e]; exact O₃.mul_mem (O₃.pow_mem hϖO _) h1
    · rw [mul_left_comm, ← map_mul, div_mul_cancel₀ y hj0]
  have keepR : N1 (lam / (j ^ 2 * ϖ ^ (M' + 2))) ∈ coeffSubring (σ := Fin D) O₃.toSubring := by
    refine mem_coeffSubring_of_mul_eq _ (U := (C j⁻¹ * N1 j) ^ 2 * (C ϖ⁻¹ * N1 ϖ) ^ (M' + 2))
      (W := C (lam / (j ^ 2 * ϖ ^ (M' + 2))))
      ((coeffSubring _).mul_mem ((coeffSubring _).pow_mem Uj _) ((coeffSubring _).pow_mem Uϖ _))
      (by rw [map_mul, map_pow, map_pow, Uj0, Uϖ0, one_pow, one_pow, one_mul]) (C_mem_coeffSubring _ memR) ?_
    have e1 : N1 (lam / (j ^ 2 * ϖ ^ (M' + 2))) * (N1 j ^ 2 * N1 ϖ ^ (M' + 2)) = C lam := by
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← N1l]; congr 1; field_simp
    calc N1 (lam / (j ^ 2 * ϖ ^ (M' + 2))) * ((C j⁻¹ * N1 j) ^ 2 * (C ϖ⁻¹ * N1 ϖ) ^ (M' + 2))
        = (N1 (lam / (j ^ 2 * ϖ ^ (M' + 2))) * (N1 j ^ 2 * N1 ϖ ^ (M' + 2))) *
            (C j⁻¹ ^ 2 * C ϖ⁻¹ ^ (M' + 2)) := by ring
      _ = C (lam * (j⁻¹ ^ 2 * ϖ⁻¹ ^ (M' + 2))) := by rw [e1, map_mul, map_mul, map_pow, map_pow]
      _ = C (lam / (j ^ 2 * ϖ ^ (M' + 2))) := by
          congr 1; rw [inv_pow, inv_pow, div_eq_mul_inv, mul_inv]
  have keepW : N1 (ϖ ^ N₁ / lam) ∈ coeffSubring (σ := Fin D) O₃.toSubring := by
    have e1 : N1 (ϖ ^ N₁ / lam) * C lam = N1 ϖ ^ N₁ := by
      rw [← N1l, ← map_mul, ← map_pow]; congr 1; field_simp
    have e : N1 (ϖ ^ N₁ / lam) = C (ϖ ^ N₁ / lam) * (C ϖ⁻¹ * N1 ϖ) ^ N₁ := by
      calc N1 (ϖ ^ N₁ / lam) = N1 (ϖ ^ N₁ / lam) * C lam * C lam⁻¹ := by
            rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hlam0, map_one, mul_one]
        _ = C lam⁻¹ * N1 ϖ ^ N₁ := by rw [e1, mul_comm]
        _ = C (ϖ ^ N₁ / lam) * (C ϖ⁻¹ * N1 ϖ) ^ N₁ := by
            have hc : C (ϖ ^ N₁ / lam) * C ϖ⁻¹ ^ N₁ = (C lam⁻¹ : MvPowerSeries (Fin D) L) := by
              rw [← map_pow, ← map_mul]; congr 1
              rw [inv_pow, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ hϖ0), one_mul]
            rw [mul_pow, ← mul_assoc, hc]
    rw [e]; exact (coeffSubring _).mul_mem (C_mem_coeffSubring _ memW) ((coeffSubring _).pow_mem Uϖ _)
  have keep3 : ∀ f ∈ O₃, N1 f ∈ coeffSubring (σ := Fin D) O₃.toSubring := by
    intro f hf
    rw [hO₃] at hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (hx | hx) | hx
      · exact keepA x hx
      · exact keepQ x hx
      · rcases hx with rfl | rfl | rfl
        · rw [N1l]; exact C_mem_coeffSubring _ memL
        · exact keepR
        · exact keepW
    | algebraMap c => exact keepA _ (hk c)
    | add x y _ _ hx hy => rw [map_add]; exact (coeffSubring _).add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact (coeffSubring _).mul_mem hx hy
  set nO := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization O₃ with hnO
  have memN : ∀ x ∈ O₃, x ∈ nO := fun x hx =>
    (mem_normalization_iff _ _).2 (isIntegral_algebraMap (R := O₃) (x := (⟨x, hx⟩ : O₃)))
  have keepN : ∀ f ∈ nO, ∀ β, coeff β (N1 f) ∈ nO := by
    intro f hf β
    rw [hnO, mem_normalization_iff] at hf ⊢
    exact isIntegral_coeff_of_isIntegral O₃ hfrac N1 N10 (fun g hg β => keep3 g hg β) hf β
  have hCoef : ∀ f ∈ nO, ∀ β, coeff β (Nl f) ∈ nO := by
    intro f hf β
    rw [cNlN1]; exact nO.mul_mem (nO.pow_mem (memN _ hρO) _) (keepN f hf β)
  let pr : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation k L :=
    { N := D
      τ := Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom (k := k) Nl
      id0 := fun f => Nl0 f
      T := lam
      ε := fun _ => false
      apply_radius := Nll }
  refine ⟨pr, rfl, fun _ => rfl, ⟨rfl, fun i => ?_⟩, ?_, ?_⟩
  · show Nl (t i) = _
    rw [Nlt]; rfl
  · intro f
    have hmv : ∀ (i : Fin (D + 1)) (h : (i : ℕ) < D),
        Nl ((Fin.snoc t lam : Fin (D + 1) → L) i) = C ((Fin.snoc t lam : Fin (D + 1) → L) i) +
          C lam * X (⟨i, h⟩ : Fin D) := by
      intro i h
      show Nl ((Fin.snoc t lam : Fin (D + 1) → L) (Fin.castSucc ⟨i, h⟩)) =
        C ((Fin.snoc t lam : Fin (D + 1) → L) (Fin.castSucc ⟨i, h⟩)) + C lam * X (⟨i, h⟩ : Fin D)
      rw [Fin.snoc_castSucc]; exact Nlt _
    have hfix : ∀ i : Fin (D + 1), D ≤ (i : ℕ) →
        Nl ((Fin.snoc t lam : Fin (D + 1) → L) i) = C ((Fin.snoc t lam : Fin (D + 1) → L) i) := by
      intro i h
      have e : i = Fin.last D := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
      rw [e, Fin.snoc_last]; exact Nll
    have h := Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.AdditiveFormalGroupLaw.doubleExpansion_eq_subst_add_of_pBasis p (Fin.snoc t lam : Fin (D + 1) → L) ht lam Nl Nl0 hmv hfix Nll f
    show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion (fun x => Nl x) (fun x => Nl x) f =
      subst (fun i : Fin D => (X (Sum.inl i) + X (Sum.inr i) +
        (if false = true then C lam * X (Sum.inl i) * X (Sum.inr i) else 0) :
          MvPowerSeries (Fin D ⊕ Fin D) L)) (Nl f)
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    exact h
  · refine ⟨memN _ memL, fun f hf β => hCoef f hf β, fun f hf n => ?_, fun c => ?_⟩
    · let F := Nl f
      let S2 : Finset (Fin D →₀ ℕ) :=
        (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => 2 * n)).filter (fun β => β.degree < 2 * n)
      have hS2 : ∀ β, β ∈ S2 ↔ β.degree < 2 * n := by
        intro β
        simp only [S2, Finset.mem_filter, Finset.mem_Iic]
        constructor
        · exact fun h => h.2
        · intro h
          refine ⟨?_, h⟩
          rw [Finsupp.le_def]
          intro s
          rw [Finsupp.coe_equivFunOnFinite_symm]
          exact (Finsupp.le_degree s β).trans h.le
      let P : MvPolynomial (Fin D) L := ∑ β ∈ S2, MvPolynomial.monomial β (coeff β F)
      have hPc : ∀ β, P.coeff β = if β.degree < 2 * n then coeff β F else 0 := by
        intro β
        simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        rw [Finset.sum_ite_eq' S2 β]
        simp only [hS2]
      let G : MvPowerSeries (Fin D) L := fun β => if β.degree < 2 * n then 0 else coeff β F / lam ^ n
      refine ⟨1, P, G, ?_, ?_, ?_, ?_, ?_⟩
      · intro d; rw [MvPolynomial.coeff_one]; split_ifs
        · exact nO.one_mem
        · exact nO.zero_mem
      · intro d; rw [hPc]; split_ifs
        · exact hCoef f hf d
        · exact nO.zero_mem
      · exact MvPolynomial.coeff_zero_one
      · intro β
        show (if β.degree < 2 * n then 0 else coeff β F / lam ^ n) ∈ nO
        split_ifs with h
        · exact nO.zero_mem
        · obtain ⟨c, hc⟩ : ∃ c, β.degree = 2 * n + c := ⟨β.degree - 2 * n, by omega⟩
          show coeff β (Nl f) / lam ^ n ∈ nO
          rw [cNlN1, hc]
          have e : (lam / (j * ϖ)) ^ (2 * n + c) * coeff β (N1 f) / lam ^ n =
              (lam / (j ^ 2 * ϖ ^ (M' + 2)) * ϖ ^ M') ^ n * (lam / (j * ϖ)) ^ c * coeff β (N1 f) := by
            rw [pow_add, pow_mul, hρ2, mul_pow]; field_simp
          rw [e]
          exact nO.mul_mem (nO.mul_mem (nO.pow_mem (memN _ hrϖ) _) (nO.pow_mem (memN _ hρO) _)) (keepN f hf β)
      · ext β
        rw [map_sub, MvPolynomial.coe_one, one_mul, MvPolynomial.coeff_coe, hPc, coeff_C_mul]
        show coeff β (Nl f) - (if β.degree < 2 * n then coeff β (Nl f) else 0) =
          lam ^ n * (if β.degree < 2 * n then 0 else coeff β (Nl f) / lam ^ n)
        split_ifs
        · rw [sub_self, mul_zero]
        · rw [sub_zero]; field_simp
    · have ha := hk c
      let G : MvPowerSeries (Fin D) L :=
        fun β => if β = 0 then 0 else lam ^ (β.degree - 1) * coeff β (T (algebraMap k L c))
      refine ⟨G, ?_, ?_⟩
      · intro β
        show (if β = 0 then 0 else lam ^ (β.degree - 1) * coeff β (T (algebraMap k L c))) ∈ nO
        split_ifs with hβ
        · exact nO.zero_mem
        · obtain ⟨b, hb⟩ := exists_degree_eq_succ_of_ne_zero hβ
          have h1 := hB _ ha β hβ
          rw [hb, Nat.add_sub_cancel] at h1
          rw [hb, Nat.add_sub_cancel]
          have e : lam ^ b * coeff β (T (algebraMap k L c)) =
              (lam / j) ^ b * (j ^ b * coeff β (T (algebraMap k L c))) := by
            rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hj0)]
          rw [e]; exact memN _ (O₃.mul_mem (O₃.pow_mem hljO _) h1)
      · ext β
        show coeff β (Nl (algebraMap k L c) - C (algebraMap k L c)) = coeff β (C lam * G)
        rw [map_sub, coeff_C_mul, coeff_C, cNl]
        show _ = lam * (if β = 0 then 0 else lam ^ (β.degree - 1) * coeff β (T (algebraMap k L c)))
        split_ifs with hβ
        · subst hβ
          rw [map_zero, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply, hT0, sub_self, mul_zero]
        · obtain ⟨b, hb⟩ := exists_degree_eq_succ_of_ne_zero hβ
          rw [hb, Nat.add_sub_cancel, sub_zero, pow_succ]; ring

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChart.AdaptedLocalPresentation

open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChart.JacobianAndPBasis
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChart.CoefficientSubring Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChart.PowerSeriesRescaling Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChart.AdaptedLocalPresentation Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
universe u

theorem aeval_mem_adjoin_range {k K : Type u} [Field k] [Field K] [Algebra k K] {q : ℕ} (θ : Fin q → K)
    (P : MvPolynomial (Fin q) k) : MvPolynomial.aeval θ P ∈ Algebra.adjoin k (Set.range θ) := by
  rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩

theorem det_submatrix_jacobianAt_mem_adjoin_range {k K : Type u} [Field k] [Field K] [Algebra k K] {q e l : ℕ} (δ : Fin e → Derivation ℤ k k)
    (θ : Fin q → K) (g : Fin l → MvPolynomial (Fin q) k) (C' : Fin l → Fin q ⊕ Fin e) :
    ((jacobianAt δ θ g).submatrix id C').det ∈ Algebra.adjoin k (Set.range θ) := by
  have hent : ∀ r c, jacobianAt δ θ g r c ∈ Algebra.adjoin k (Set.range θ) := by
    intro r c
    cases c with
    | inl i => exact aeval_mem_adjoin_range θ _
    | inr m => exact aeval_mem_adjoin_range θ _
  rw [Matrix.det_apply]
  refine Subalgebra.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (Subalgebra.prod_mem _ fun i _ => hent _ _) _

theorem isPBasis_snoc_of_transcendental_of_adjoin_eq_top (p : ℕ) [Fact p.Prime] {K L : Type u} [Field K] [Field L] [Algebra K L] [CharP K p]
    [CharP L p] {D : ℕ} (τ : Fin D → K) (hτ : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p τ) (lam : L) (hlam : Transcendental K lam)
    (hadj : IntermediateField.adjoin K {lam} = ⊤) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Fin.snoc (algebraMap K L ∘ τ) lam : Fin (D + 1) → L) := by
  let φ : Polynomial K →+* L := (Polynomial.aeval lam).toRingHom
  have hφ : ∀ r, φ r = Polynomial.aeval lam r := fun r => rfl
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    by_contra hne
    exact hlam ⟨r, hne, hr⟩
  have hsurj : ∀ z : L, ∃ a b, φ b ≠ 0 ∧ z = φ a / φ b := by
    intro z
    have hz : z ∈ IntermediateField.adjoin K ({lam} : Set L) := by rw [hadj]; trivial
    obtain ⟨r, s, hz⟩ := (IntermediateField.mem_adjoin_simple_iff K z).1 hz
    by_cases hs : Polynomial.aeval lam s = 0
    · refine ⟨0, 1, by rw [map_one]; exact one_ne_zero, ?_⟩
      rw [hz, hs, div_zero, map_zero, zero_div]
    · exact ⟨r, s, hs, hz⟩
  have hb := Desingularization.LogResolution.PBasisDegree.PDegree.isPBasis_comp_of_injective_of_div_surjective p (Desingularization.LogResolution.PBasisDegree.PDegree.xConsC τ)
    (Desingularization.LogResolution.PBasisDegree.PDegree.isPBasis_xConsC p τ hτ) φ hinj hsurj
  have hr := Desingularization.LogResolution.PBasisDegree.PDegree.isPBasis_comp_equiv p _ finSuccEquivLast hb
  have e : ((φ ∘ Desingularization.LogResolution.PBasisDegree.PDegree.xConsC τ) ∘ finSuccEquivLast : Fin (D + 1) → L) =
      Fin.snoc (algebraMap K L ∘ τ) lam := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last, Function.comp_apply, finSuccEquivLast_last, Function.comp_apply, hφ]
      simp [Desingularization.LogResolution.PBasisDegree.PDegree.xConsC]
    · rw [Fin.snoc_castSucc, Function.comp_apply, finSuccEquivLast_castSucc, Function.comp_apply, hφ]
      simp [Desingularization.LogResolution.PBasisDegree.PDegree.xConsC]
  rw [e] at hr
  exact hr

theorem exists_mem_eq_div_of_adjoin_eq_top {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    (A : Subalgebra k K) (hA : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (lam : L)
    (hadj : IntermediateField.adjoin K {lam} = ⊤) (O : Subalgebra k L)
    (hAO : ∀ a ∈ A, algebraMap K L a ∈ O) (hlO : lam ∈ O) :
    ∀ x : L, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b := by
  have clear : ∀ r : Polynomial K, ∃ b ∈ A, b ≠ 0 ∧ algebraMap K L b * Polynomial.aeval lam r ∈ O := by
    intro r
    induction r using Polynomial.induction_on' with
    | add r1 r2 h1 h2 =>
      obtain ⟨b1, hb1, hb10, h1⟩ := h1
      obtain ⟨b2, hb2, hb20, h2⟩ := h2
      refine ⟨b1 * b2, A.mul_mem hb1 hb2, mul_ne_zero hb10 hb20, ?_⟩
      have e : algebraMap K L (b1 * b2) * Polynomial.aeval lam (r1 + r2) =
          algebraMap K L b2 * (algebraMap K L b1 * Polynomial.aeval lam r1) +
            algebraMap K L b1 * (algebraMap K L b2 * Polynomial.aeval lam r2) := by
        rw [map_add, map_mul]; ring
      rw [e]; exact O.add_mem (O.mul_mem (hAO _ hb2) h1) (O.mul_mem (hAO _ hb1) h2)
    | monomial n c =>
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA c
      refine ⟨b, hb, hb0, ?_⟩
      have hb' : algebraMap K L b ≠ 0 := (map_ne_zero _).2 hb0
      have e : algebraMap K L b * Polynomial.aeval lam (Polynomial.monomial n (a / b)) =
          algebraMap K L a * lam ^ n := by
        rw [Polynomial.aeval_monomial, map_div₀]; field_simp
      rw [e]; exact O.mul_mem (hAO _ ha) (O.pow_mem hlO _)
  intro x
  have hx : x ∈ IntermediateField.adjoin K ({lam} : Set L) := by rw [hadj]; trivial
  obtain ⟨r, s, hx⟩ := (IntermediateField.mem_adjoin_simple_iff K x).1 hx
  by_cases hs : Polynomial.aeval lam s = 0
  · exact ⟨0, O.zero_mem, 1, O.one_mem, one_ne_zero, by rw [hx, hs, div_zero, zero_div]⟩
  · obtain ⟨br, hbr, hbr0, hr⟩ := clear r
    obtain ⟨bs, hbs, hbs0, hs'⟩ := clear s
    have hbr' : algebraMap K L br ≠ 0 := (map_ne_zero _).2 hbr0
    have hbs' : algebraMap K L bs ≠ 0 := (map_ne_zero _).2 hbs0
    refine ⟨algebraMap K L bs * (algebraMap K L br * Polynomial.aeval lam r), O.mul_mem (hAO _ hbs) hr,
      algebraMap K L br * (algebraMap K L bs * Polynomial.aeval lam s), O.mul_mem (hAO _ hbr) hs',
      mul_ne_zero hbr' (mul_ne_zero hbs' hs), ?_⟩
    rw [hx]; field_simp

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChart.JacobianAndPBasis
