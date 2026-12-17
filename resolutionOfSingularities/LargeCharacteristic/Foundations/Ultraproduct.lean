import LargeCharacteristic.Foundations.PBasisFacts
import LargeCharacteristic.SaturatedField

noncomputable section

namespace LargeCharacteristic

variable {I : Type*} (U : Ultrafilter I) (K : I → Type*) [∀ i, Field (K i)]

def ultraproductIdeal : Ideal (∀ i, K i) where
  carrier := {f | ∀ᶠ i in (U : Filter I), f i = 0}
  add_mem' {f g} hf hg := by
    filter_upwards [hf, hg] with i h₁ h₂
    simp [h₁, h₂]
  zero_mem' := Filter.Eventually.of_forall fun _ => rfl
  smul_mem' c f hf := by
    filter_upwards [hf] with i h
    simp [h]

theorem ultraproductIdeal_isMaximal : (ultraproductIdeal U K).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J f hIJ hf hfJ => ?_⟩
  · have h' : ∀ᶠ i in (U : Filter I), (1 : ∀ i, K i) i = 0 := h
    obtain ⟨i, hi⟩ := h'.exists
    exact one_ne_zero hi
  · have hf' : ∀ᶠ i in (U : Filter I), f i ≠ 0 := Ultrafilter.eventually_not.mpr hf
    have h1 : (1 : ∀ i, K i) - (fun i => (f i)⁻¹) * f ∈ ultraproductIdeal U K := by
      show ∀ᶠ i in (U : Filter I), ((1 : ∀ i, K i) - (fun i => (f i)⁻¹) * f) i = 0
      filter_upwards [hf'] with i hi
      simp [hi]
    have := J.add_mem (hIJ h1) (J.mul_mem_left (fun i => (f i)⁻¹) hfJ)
    simpa using this

abbrev Ultraproduct : Type _ :=
  (∀ i, K i) ⧸ ultraproductIdeal U K

instance Ultraproduct.instField : Field (Ultraproduct U K) :=
  haveI := ultraproductIdeal_isMaximal U K
  Ideal.Quotient.field _

abbrev Ultraproduct.mk : (∀ i, K i) →+* Ultraproduct U K :=
  Ideal.Quotient.mk _

abbrev Ultraproduct.diag (k : Type*) [Field k] : k →+* Ultraproduct U (fun _ : I => k) :=
  (Ultraproduct.mk U fun _ : I => k).comp (RingHom.pi fun _ => RingHom.id k)

variable {U K}

theorem ultraproduct_isPIndependent {p : ℕ} {J : Type*} (b : J → ∀ i, K i)
    (h : ∀ᶠ i in (U : Filter I), IsPIndependent p fun j => b j i) :
    IsPIndependent p fun j => Ultraproduct.mk U K (b j) := by
  classical
  intro a ha hcomb
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · ext μ
    by_contra hμ
    have hμs : μ ∈ a.support := Finsupp.mem_support_iff.mpr hμ
    have hr := ha μ hμs
    have hJ : IsEmpty J := ⟨fun j => Nat.not_lt_zero _ (hr j)⟩
    have hμ0 : ∀ ν : J →₀ ℕ, ν = 0 := fun ν => by ext j; exact isEmptyElim j
    have hsupp : a.support = {0} := by
      ext ν
      rw [hμ0 ν, Finset.mem_singleton, Finsupp.mem_support_iff]
      simp only [iff_true]
      have h0 := hμ0 μ
      subst h0
      simpa using hμ
    unfold PBasis.combination at hcomb
    rw [Finsupp.sum, hsupp, Finset.sum_singleton, pow_zero, one_mul, PBasis.monomial_zero] at hcomb
    exact one_ne_zero hcomb
  · obtain ⟨L, hL1, hL0⟩ : ∃ L : Ultraproduct U K → (∀ i, K i),
        (∀ x, Ultraproduct.mk U K (L x) = x) ∧ L 0 = 0 := by
      refine ⟨fun x => if x = 0 then 0 else Function.surjInv Ideal.Quotient.mk_surjective x,
        fun x => ?_, by simp⟩
      by_cases hx : x = 0
      · simp [hx]
      · simp only [hx, if_false]
        exact Function.surjInv_eq _ x
    let ai : ∀ i, (J →₀ ℕ) →₀ K i := fun i => a.mapRange (fun x => L x i) (by simp [hL0])
    have hcomb_i : ∀ i, PBasis.combination p (fun j => b j i) (ai i) =
        ∑ μ ∈ a.support, L (a μ) i ^ p * ∏ j ∈ μ.support, b j i ^ μ j := by
      intro i
      unfold PBasis.combination
      rw [Finsupp.sum_mapRange_index (by intro μ; simp [zero_pow hp.ne'])]
      rfl
    have hmk : Ultraproduct.mk U K (fun i => PBasis.combination p (fun j => b j i) (ai i)) =
        PBasis.combination p (fun j => Ultraproduct.mk U K (b j)) a := by
      simp_rw [hcomb_i]
      have e : (fun i => ∑ μ ∈ a.support, L (a μ) i ^ p * ∏ j ∈ μ.support, b j i ^ μ j) =
          ∑ μ ∈ a.support, L (a μ) ^ p * ∏ j ∈ μ.support, b j ^ μ j := by
        ext i
        simp [Finset.sum_apply, Finset.prod_apply]
      rw [e, map_sum]
      unfold PBasis.combination
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_mul, map_pow, hL1, map_prod]
      simp [PBasis.monomial, Finsupp.prod, map_pow]
    rw [hcomb] at hmk
    have hz : ∀ᶠ i in (U : Filter I), PBasis.combination p (fun j => b j i) (ai i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mp hmk
    have hai : ∀ᶠ i in (U : Filter I), ai i = 0 := by
      filter_upwards [hz, h] with i hzi hi
      refine hi (ai i) (fun μ hμ => ha μ ?_) hzi
      exact Finsupp.support_mapRange hμ
    ext μ
    rw [← hL1 (a μ)]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    show ∀ᶠ i in (U : Filter I), L (a μ) i = 0
    filter_upwards [hai] with i hi
    have := congrArg (fun f => f μ) hi
    simpa [ai] using this

theorem ultraproduct_exists_powerSeriesHom (σ : Type*) :
    ∃ Φ : (∀ i, MvPowerSeries σ (K i)) →+* MvPowerSeries σ (Ultraproduct U K),
      ∀ (f : ∀ i, MvPowerSeries σ (K i)) (n : σ →₀ ℕ),
        MvPowerSeries.coeff n (Φ f) = Ultraproduct.mk U K fun i => MvPowerSeries.coeff n (f i) := by
  classical
  let Φ : (∀ i, MvPowerSeries σ (K i)) → MvPowerSeries σ (Ultraproduct U K) :=
    fun f n => Ultraproduct.mk U K fun i => MvPowerSeries.coeff n (f i)
  have hΦ : ∀ f n, MvPowerSeries.coeff n (Φ f) = Ultraproduct.mk U K fun i =>
      MvPowerSeries.coeff n (f i) := fun f n => rfl
  refine ⟨{ toFun := Φ, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hΦ⟩
  · ext n
    rw [hΦ, MvPowerSeries.coeff_one]
    by_cases h : n = 0
    · simp only [h, if_true, Pi.one_apply, MvPowerSeries.coeff_one]
      exact map_one _
    · simp only [h, if_false, Pi.one_apply, MvPowerSeries.coeff_one]
      exact map_zero _
  · intro f g
    ext n
    rw [hΦ, MvPowerSeries.coeff_mul]
    have : (fun i => MvPowerSeries.coeff n ((f * g) i)) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (fun i => MvPowerSeries.coeff p.1 (f i)) *
          (fun i => MvPowerSeries.coeff p.2 (g i)) := by
      ext i
      simp [MvPowerSeries.coeff_mul, Finset.sum_apply]
    rw [this, map_sum]
    simp only [map_mul, hΦ]
  · ext n
    rw [hΦ]
    simp only [Pi.zero_apply, map_zero]
    exact map_zero _
  · intro f g
    ext n
    rw [hΦ, map_add, hΦ, hΦ, ← map_add]
    rfl

open Polynomial

private noncomputable def ultraproductLift (U : Ultrafilter I) (K : I → Type*) [∀ i, Field (K i)] :
    Ultraproduct U K → ∀ i, K i := by
  classical
  exact fun x => if x = 0 then 0 else Function.surjInv Ideal.Quotient.mk_surjective x

private theorem ultraproduct_mk_lift (x : Ultraproduct U K) : Ultraproduct.mk U K (ultraproductLift U K x) = x := by
  classical
  unfold ultraproductLift
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, if_false]
    exact Function.surjInv_eq _ x

private theorem ultraproduct_lift_zero : ultraproductLift U K 0 = 0 := by
  classical
  simp [ultraproductLift]

private noncomputable def ultraproductLiftPoly (q : (Ultraproduct U K)[X]) (i : I) : (K i)[X] :=
  q.sum fun n c => monomial n (ultraproductLift U K c i)

private theorem ultraproduct_coeff_ultraproductLiftPoly (q : (Ultraproduct U K)[X]) (i : I) (n : ℕ) :
    (ultraproductLiftPoly q i).coeff n = ultraproductLift U K (q.coeff n) i := by
  classical
  unfold ultraproductLiftPoly
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_eq_single n]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hn
    rw [Polynomial.notMem_support_iff] at hn
    simp [hn, ultraproduct_lift_zero]

private theorem ultraproduct_natDegree_ultraproductLiftPoly_le (q : (Ultraproduct U K)[X]) (i : I) :
    (ultraproductLiftPoly q i).natDegree ≤ q.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [ultraproduct_coeff_ultraproductLiftPoly, Polynomial.coeff_eq_zero_of_natDegree_lt hN, ultraproduct_lift_zero]
  rfl

private theorem ultraproduct_eval_ultraproductLiftPoly (q : (Ultraproduct U K)[X]) (z : ∀ i, K i) :
    Ultraproduct.mk U K (fun i => (ultraproductLiftPoly q i).eval (z i)) = q.eval (Ultraproduct.mk U K z) := by
  classical
  have e : (fun i => (ultraproductLiftPoly q i).eval (z i)) =
      ∑ n ∈ q.support, ultraproductLift U K (q.coeff n) * z ^ n := by
    ext i
    simp only [ultraproductLiftPoly, Polynomial.sum_def, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
      Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]
  rw [e, map_sum, Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, map_pow, ultraproduct_mk_lift]

private theorem ultraproduct_mk_eq_zero_iff (f : ∀ i, K i) :
    Ultraproduct.mk U K f = 0 ↔ ∀ᶠ i in (U : Filter I), f i = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

private theorem ultraproduct_mk_eq_mk_iff (f g : ∀ i, K i) :
    Ultraproduct.mk U K f = Ultraproduct.mk U K g ↔ ∀ᶠ i in (U : Filter I), f i = g i := by
  rw [← sub_eq_zero, ← map_sub, ultraproduct_mk_eq_zero_iff]
  simp [sub_eq_zero]

private theorem ultraproduct_coe_ultraproductLiftPoly_hom (Φ : (∀ i, MvPowerSeries Unit (K i)) →+* MvPowerSeries Unit (Ultraproduct U K))
    (hΦ : ∀ (f : ∀ i, MvPowerSeries Unit (K i)) (n : Unit →₀ ℕ),
      MvPowerSeries.coeff n (Φ f) = Ultraproduct.mk U K fun i => MvPowerSeries.coeff n (f i))
    (q : (Ultraproduct U K)[X]) :
    Φ (fun i => ((ultraproductLiftPoly q i : (K i)[X]) : PowerSeries (K i))) = (q : PowerSeries _) := by
  ext n
  rw [Polynomial.coeff_coe]
  change MvPowerSeries.coeff (Finsupp.single () n) (Φ _) = _
  rw [hΦ]
  have e : ∀ i, MvPowerSeries.coeff (Finsupp.single () n)
      (((ultraproductLiftPoly q i : (K i)[X]) : PowerSeries (K i)) : MvPowerSeries Unit (K i)) =
        (ultraproductLiftPoly q i).coeff n := fun i => Polynomial.coeff_coe _ n
  simp only [e, ultraproduct_coeff_ultraproductLiftPoly, ultraproduct_mk_lift]

private theorem ultraproduct_coe_derivative_ultraproductLiftPoly_hom
    (Φ : (∀ i, MvPowerSeries Unit (K i)) →+* MvPowerSeries Unit (Ultraproduct U K))
    (hΦ : ∀ (f : ∀ i, MvPowerSeries Unit (K i)) (n : Unit →₀ ℕ),
      MvPowerSeries.coeff n (Φ f) = Ultraproduct.mk U K fun i => MvPowerSeries.coeff n (f i))
    (q : (Ultraproduct U K)[X]) :
    Φ (fun i => ((derivative (ultraproductLiftPoly q i) : (K i)[X]) : PowerSeries (K i))) =
      (derivative q : PowerSeries _) := by
  ext n
  rw [Polynomial.coeff_coe]
  change MvPowerSeries.coeff (Finsupp.single () n) (Φ _) = _
  rw [hΦ]
  have e : ∀ i, MvPowerSeries.coeff (Finsupp.single () n)
      (((derivative (ultraproductLiftPoly q i) : (K i)[X]) : PowerSeries (K i)) : MvPowerSeries Unit (K i)) =
        (derivative (ultraproductLiftPoly q i)).coeff n := fun i => Polynomial.coeff_coe _ n
  simp only [e, Polynomial.coeff_derivative, ultraproduct_coeff_ultraproductLiftPoly]
  have : (fun i => ultraproductLift U K (q.coeff (n + 1)) i * ((n : K i) + 1)) =
      ultraproductLift U K (q.coeff (n + 1)) * ((n : ∀ i, K i) + 1) := by
    ext i
    simp
  rw [this, map_mul, ultraproduct_mk_lift, RingHom.map_add, map_one, map_natCast (Ultraproduct.mk U K)]

private theorem ultraproduct_separable_eventually {p : (Ultraproduct U K)[X]} (hp : p.Separable) :
    ∀ᶠ i in (U : Filter I), (ultraproductLiftPoly p i).Separable := by
  classical
  obtain ⟨a, b, hab⟩ := hp
  obtain ⟨Φ, hΦ⟩ := ultraproduct_exists_powerSeriesHom (U := U) (K := K) Unit
  let G : ∀ i, (K i)[X] := fun i =>
    ultraproductLiftPoly a i * ultraproductLiftPoly p i + ultraproductLiftPoly b i * derivative (ultraproductLiftPoly p i)
  have hG : Φ (fun i => ((G i : (K i)[X]) : PowerSeries (K i))) = 1 := by
    have e : (fun i => ((G i : (K i)[X]) : PowerSeries (K i))) =
        (fun i => ((ultraproductLiftPoly a i : (K i)[X]) : PowerSeries (K i))) *
          (fun i => ((ultraproductLiftPoly p i : (K i)[X]) : PowerSeries (K i))) +
        (fun i => ((ultraproductLiftPoly b i : (K i)[X]) : PowerSeries (K i))) *
          (fun i => ((derivative (ultraproductLiftPoly p i) : (K i)[X]) : PowerSeries (K i))) := by
      ext i : 1
      simp [G, Polynomial.coe_mul, Polynomial.coe_add]
    rw [e, map_add, map_mul, map_mul, ultraproduct_coe_ultraproductLiftPoly_hom Φ hΦ, ultraproduct_coe_ultraproductLiftPoly_hom Φ hΦ,
      ultraproduct_coe_ultraproductLiftPoly_hom Φ hΦ, ultraproduct_coe_derivative_ultraproductLiftPoly_hom Φ hΦ, ← Polynomial.coe_mul,
      ← Polynomial.coe_mul, ← Polynomial.coe_add, hab, Polynomial.coe_one]
  let D := max (a.natDegree + p.natDegree) (b.natDegree + p.natDegree)
  have hcoef : ∀ m : ℕ, ∀ᶠ i in (U : Filter I), (G i).coeff m = (1 : (K i)[X]).coeff m := by
    intro m
    rw [← ultraproduct_mk_eq_mk_iff]
    have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single () m)) hG
    rw [hΦ] at h1
    have e : ∀ i, MvPowerSeries.coeff (Finsupp.single () m)
        (((G i : (K i)[X]) : PowerSeries (K i)) : MvPowerSeries Unit (K i)) = (G i).coeff m :=
      fun i => Polynomial.coeff_coe _ m
    simp only [e] at h1
    rw [h1]
    have h2 : (fun i => (1 : (K i)[X]).coeff m) = if m = 0 then 1 else 0 := by
      ext i
      by_cases hm : m = 0 <;> simp [hm, Polynomial.coeff_one]
    rw [h2, MvPowerSeries.coeff_one]
    by_cases hm : m = 0 <;> simp [hm]
  have hall : ∀ᶠ i in (U : Filter I), ∀ m ∈ Finset.range (D + 1),
      (G i).coeff m = (1 : (K i)[X]).coeff m :=
    (Filter.eventually_all_finset _).mpr fun m _ => hcoef m
  filter_upwards [hall] with i hi
  refine ⟨ultraproductLiftPoly a i, ultraproductLiftPoly b i, ?_⟩
  ext m
  by_cases hm : m ≤ D
  · exact hi m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  · push Not at hm
    have hdeg : (G i).natDegree ≤ D := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le_max ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans
          (add_le_add (ultraproduct_natDegree_ultraproductLiftPoly_le a i) (ultraproduct_natDegree_ultraproductLiftPoly_le p i))
      · exact (Polynomial.natDegree_mul_le).trans (add_le_add (ultraproduct_natDegree_ultraproductLiftPoly_le b i)
          ((Polynomial.natDegree_derivative_le _).trans
            ((Nat.sub_le _ _).trans (ultraproduct_natDegree_ultraproductLiftPoly_le p i))))
    show (G i).coeff m = _
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hm), Polynomial.coeff_one,
      if_neg (by omega)]

theorem ultraproduct_isSepClosed (h : ∀ᶠ i in (U : Filter I), IsSepClosed (K i)) :
    IsSepClosed (Ultraproduct U K) := by
  classical
  apply IsSepClosed.of_exists_root
  intro p hmon hirr hsep
  have hdeg : 0 < p.natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hirr)
  have hone : ∀ᶠ i in (U : Filter I), ultraproductLift U K 1 i = 1 := by
    rw [← ultraproduct_mk_eq_mk_iff, ultraproduct_mk_lift]
    exact (map_one (Ultraproduct.mk U K)).symm
  have hgood : ∀ᶠ i in (U : Filter I), ∃ x, (ultraproductLiftPoly p i).IsRoot x := by
    filter_upwards [h, hone, ultraproduct_separable_eventually hsep] with i hi h1 hs
    have hc : (ultraproductLiftPoly p i).coeff p.natDegree ≠ 0 := by
      rw [ultraproduct_coeff_ultraproductLiftPoly, hmon.coeff_natDegree, h1]
      exact one_ne_zero
    have hd : (ultraproductLiftPoly p i).degree ≠ 0 := by
      intro h0
      have hle := Polynomial.le_natDegree_of_ne_zero hc
      rw [Polynomial.degree_eq_natDegree (fun h0' => hc (by rw [h0', Polynomial.coeff_zero]))] at h0
      norm_cast at h0
      omega
    exact IsSepClosed.exists_root _ hd hs
  let z : ∀ i, K i := fun i => Classical.epsilon fun x => (ultraproductLiftPoly p i).IsRoot x
  refine ⟨Ultraproduct.mk U K z, ?_⟩
  rw [← ultraproduct_eval_ultraproductLiftPoly, ultraproduct_mk_eq_zero_iff]
  filter_upwards [hgood] with i hi
  exact Classical.epsilon_spec hi

theorem ultraproduct_diag_isPSeparable {p : ℕ} (U : Ultrafilter I) (k : Type*) [Field k] :
    IsPSeparable p (Ultraproduct.diag U k) := by
  intro s hs
  exact ultraproduct_isPIndependent (p := p) (U := U) (K := fun _ => k) (J := s) (fun j _ => (j : k))
    (Filter.Eventually.of_forall fun _ => hs)

section Saturation

variable {L : ℕ → Type*} [∀ i, Field (L i)] {V : Ultrafilter ℕ}

private noncomputable def ultraproductLiftMv (F : MvPolynomial ℕ (Ultraproduct V L)) (i : ℕ) : MvPolynomial ℕ (L i) :=
  ∑ m ∈ F.support, MvPolynomial.monomial m (ultraproductLift V L (F.coeff m) i)

private theorem ultraproduct_eval_ultraproductLiftMv (F : MvPolynomial ℕ (Ultraproduct V L)) (w : ℕ → ∀ i, L i) :
    Ultraproduct.mk V L (fun i => MvPolynomial.eval (fun n => w n i) (ultraproductLiftMv F i)) =
      MvPolynomial.eval (fun n => Ultraproduct.mk V L (w n)) F := by
  classical
  have e : (fun i => MvPolynomial.eval (fun n => w n i) (ultraproductLiftMv F i)) =
      ∑ m ∈ F.support, ultraproductLift V L (F.coeff m) * ∏ n ∈ m.support, w n ^ m n := by
    ext i
    simp only [ultraproductLiftMv, map_sum, MvPolynomial.eval_monomial, Finsupp.prod, Finset.sum_apply,
      Pi.mul_apply, Finset.prod_apply, Pi.pow_apply]
  rw [e, map_sum, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, ultraproduct_mk_lift, map_prod]
  simp [map_pow]

end Saturation

theorem ultraproduct_exists_common_zero {L : ℕ → Type*} [∀ i, Field (L i)] (V : Ultrafilter ℕ)
    (hV : (V : Filter ℕ) ≤ Filter.cofinite) (S : Set (MvPolynomial ℕ (Ultraproduct V L)))
    (hS : S.Countable)
    (hfin : ∀ F : Finset (MvPolynomial ℕ (Ultraproduct V L)), ↑F ⊆ S →
      ∃ x : ℕ → Ultraproduct V L, ∀ f ∈ F, MvPolynomial.eval x f = 0) :
    ∃ x : ℕ → Ultraproduct V L, ∀ f ∈ S, MvPolynomial.eval x f = 0 := by
  classical
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · exact ⟨0, by simp [hSe]⟩
  obtain ⟨E, hE⟩ := hS.exists_eq_range hSne

  have hz : ∀ r : ℕ, ∃ x : ℕ → Ultraproduct V L, ∀ j ≤ r, MvPolynomial.eval x (E j) = 0 := by
    intro r
    obtain ⟨x, hx⟩ := hfin ((Finset.range (r + 1)).image E) (by
      intro f hf
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hf
      obtain ⟨j, -, rfl⟩ := hf
      rw [hE]
      exact ⟨j, rfl⟩)
    exact ⟨x, fun j hj => hx _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)⟩
  choose z hzr using hz
  let w : ℕ → ℕ → ∀ i, L i := fun r n => ultraproductLift V L (z r n)
  let A : ℕ → Set ℕ := fun r => {i | r ≤ i ∧ ∀ j ≤ r,
    MvPolynomial.eval (fun n => w r n i) (ultraproductLiftMv (E j) i) = 0}
  have hA : ∀ r, A r ∈ (V : Filter ℕ) := by
    intro r
    have h1 : {i : ℕ | r ≤ i} ∈ (V : Filter ℕ) := by
      apply hV
      have : {i : ℕ | r ≤ i}ᶜ = Set.Iio r := by ext i; simp
      rw [Filter.mem_cofinite, this]
      exact Set.finite_Iio r
    have h2 : ∀ j ≤ r, ∀ᶠ i in (V : Filter ℕ),
        MvPolynomial.eval (fun n => w r n i) (ultraproductLiftMv (E j) i) = 0 := by
      intro j hj
      rw [← ultraproduct_mk_eq_zero_iff, ultraproduct_eval_ultraproductLiftMv]
      simp only [w, ultraproduct_mk_lift]
      exact hzr r j hj
    have h3 : ∀ᶠ i in (V : Filter ℕ), ∀ j ∈ Finset.range (r + 1),
        MvPolynomial.eval (fun n => w r n i) (ultraproductLiftMv (E j) i) = 0 :=
      (Filter.eventually_all_finset _).mpr fun j hj =>
        h2 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    filter_upwards [h1, h3] with i hi1 hi3
    exact ⟨hi1, fun j hj => hi3 j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩
  let ρ : ℕ → ℕ := fun i => Nat.findGreatest (fun r => i ∈ A r) i
  let xf : ℕ → ∀ i, L i := fun n i => w (ρ i) n i
  refine ⟨fun n => Ultraproduct.mk V L (xf n), fun f hf => ?_⟩
  rw [hE] at hf
  obtain ⟨j, rfl⟩ := hf
  rw [← ultraproduct_eval_ultraproductLiftMv, ultraproduct_mk_eq_zero_iff]
  filter_upwards [hA j] with i hi
  have hρ : j ≤ ρ i := Nat.le_findGreatest hi.1 hi
  have hspec : i ∈ A (ρ i) := Nat.findGreatest_spec (P := fun r => i ∈ A r) hi.1 hi
  exact hspec.2 j hρ

end LargeCharacteristic

end
