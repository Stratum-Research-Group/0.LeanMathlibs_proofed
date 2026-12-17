import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedChartOnBasicOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.TaylorLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.AdicFlatnessCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.RelativeFrobenius
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart

universe u

def ExistsAdicCompletionCharP (p : ℕ) : Prop :=
  ∀ (Rb : Type u) [CommRing Rb] [IsDomain Rb] [IsNoetherianRing Rb] [CharP Rb p] (π : Rb), π ≠ 0 → ¬ IsUnit π →
    ∃ (B : Type u) (_ : CommRing B) (_ : CharP B p) (o : Rb →+* B),
      IsAdicComplete (Ideal.span {o π}) B ∧ IsSMulRegular B (o π) ∧
      ∀ m : ℕ, (∀ b : B, ∃ x : Rb, ∃ y : B, b - o x = o π ^ m * y) ∧
        ∀ x : Rb, (∃ y : B, o x = o π ^ m * y) → ∃ z : Rb, x = π ^ m * z

variable {p : ℕ} [hp : Fact p.Prime]

theorem isAdicClosed_self {C : Type*} [CommRing C] (cc : Ideal C) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsAdicClosed cc cc :=
  le_antisymm (iInf_le_of_le 1 (by rw [pow_one, sup_idem])) (le_iInf fun _ => le_sup_left)

theorem existsCharPChartMap_of_existsAdicCompletionCharP (hC : ExistsAdicCompletionCharP.{u} p) : ExistsCharPChartMap.{u} p := by
  intro n S _ C R _ πR ι hπι hmod Rb _ _ _ _ πRb hπ0 e1 he1s he1k xb hπxb hcomp
  classical
  have _iN := C.noeth
  let J : Ideal S := Ideal.span {(p : S), C.monomial}
  have hxJ : C.monomial ∈ J := Ideal.subset_span (by simp)
  have hpJ' : (p : S) ∈ J := Ideal.subset_span (by simp)
  have hFFJ : Ideal.span {C.definingEquation p} ≤ J := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show (p : S) - C.monomial * C.g ∈ J
    exact J.sub_mem hpJ' (J.mul_mem_right _ hxJ)
  have hpJ : Ideal.span {(p : S)} ≤ J := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hpJ'
  let ιJ : R →+* S ⧸ J := (Ideal.Quotient.factor hFFJ).comp ι
  have hιJ : ∀ x s, ι x = Ideal.Quotient.mk _ s → ιJ x = Ideal.Quotient.mk J s := fun x s h => by
    show Ideal.Quotient.factor hFFJ (ι x) = _; rw [h, Ideal.Quotient.factor_mk]
  have hJFF : ∀ s ∈ J, ∃ y : S, Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) s = Ideal.Quotient.mk _ (C.monomial * y) := by
    intro s hs
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hs
    refine ⟨a * C.g + b, ?_⟩
    rw [Ideal.Quotient.eq]
    refine Ideal.mem_span_singleton'.2 ⟨a, ?_⟩
    rw [← hab]; show a * ((p : S) - C.monomial * C.g) = _; ring
  have hιJs : Function.Surjective ιJ := by
    intro z
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, y, hxy⟩ := (hmod 1).1 s
    refine ⟨x, ?_⟩
    have h := congrArg (Ideal.Quotient.factor hFFJ) hxy
    rw [map_sub, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, pow_one,
      Ideal.Quotient.eq_zero_iff_mem.2 (J.mul_mem_right _ hxJ), sub_eq_zero] at h
    exact h.symm
  have hιJk : RingHom.ker ιJ = Ideal.span {πR} := by
    ext x
    rw [RingHom.mem_ker]
    constructor
    · intro hx
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (ι x)
      have h1 : Ideal.Quotient.mk J s = 0 := by rw [← hιJ x s hs.symm]; exact hx
      obtain ⟨y, hy⟩ := hJFF s (Ideal.Quotient.eq_zero_iff_mem.1 h1)
      obtain ⟨z, hz⟩ := (hmod 1).2 x ⟨y, by rw [← hs, hy, pow_one]⟩
      rw [hz, pow_one]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · intro hx
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [map_mul, hιJ πR C.monomial hπι, Ideal.Quotient.eq_zero_iff_mem.2 hxJ, mul_zero]
  let κ1 : R ⧸ Ideal.span {πR} ≃+* S ⧸ J :=
    (Ideal.quotEquivOfEq hιJk.symm).trans (RingHom.quotientKerEquivOfSurjective hιJs)
  have hκ1 : ∀ x, κ1 (Ideal.Quotient.mk _ x) = ιJ x := fun x => by
    rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
  have hκ1s : ∀ x s, ι x = Ideal.Quotient.mk _ s → κ1.symm (Ideal.Quotient.mk J s) = Ideal.Quotient.mk _ x :=
    fun x s h => by rw [RingEquiv.symm_apply_eq, hκ1, hιJ x s h]
  let e1b : R ⧸ Ideal.span {πR} →+* Rb ⧸ Ideal.span {πRb} :=
    Ideal.Quotient.lift _ e1 (fun a ha => by rw [← RingHom.mem_ker, he1k]; exact ha)
  have he1b : ∀ x, e1b (Ideal.Quotient.mk _ x) = e1 x := fun x => Ideal.Quotient.lift_mk _ _ _
  have he1binj : ∀ z, e1b z = 0 → z = 0 := by
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [he1b, ← RingHom.mem_ker, he1k] at hz
    exact Ideal.Quotient.eq_zero_iff_mem.2 hz
  have hunit_of_J : J = ⊤ → IsUnit πRb := by
    intro hJ
    have _ : Subsingleton (S ⧸ J) := Ideal.Quotient.subsingleton_iff.2 hJ
    have h1 : (1 : R) ∈ RingHom.ker e1 := by rw [he1k, ← hιJk, RingHom.mem_ker]; exact Subsingleton.elim _ _
    rw [RingHom.mem_ker, map_one, ← map_one (Ideal.Quotient.mk (Ideal.span {πRb})),
      Ideal.Quotient.eq_zero_iff_mem] at h1
    exact Ideal.span_singleton_eq_top.1 ((Ideal.eq_top_iff_one _).2 h1)
  set q := Ideal.Quotient.mk (Ideal.span {(p : S)}) with hq
  have hSp : IsAdicComplete (Ideal.span {q C.monomial}) (S ⧸ Ideal.span {(p : S)}) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.AdicQuotientLocalization.isAdicComplete_quotient_span_sub_mul (p : S) C.monomial 0 (p : S) (by rw [mul_zero, sub_zero]) C.complete
  have hJq : ∀ s ∈ J, q s ∈ Ideal.span {q C.monomial} := by
    intro s hs
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hs
    rw [← hab, map_add, map_mul, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl : (p : S) ∈ Ideal.span {(p : S)}), mul_zero, zero_add]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hqJ : ∀ s, q s ∈ Ideal.span {q C.monomial} → s ∈ J := by
    intro s hs
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hs
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
    have h1 : s - w * C.monomial ∈ Ideal.span {(p : S)} := by rw [← Ideal.Quotient.eq, map_mul]; exact hc.symm
    have h3 : s = (s - w * C.monomial) + w * C.monomial := by ring
    rw [h3]; exact J.add_mem (hpJ h1) (J.mul_mem_left _ hxJ)
  by_cases hu : IsUnit πRb
  · have hJ : J = ⊤ := by
      have _ : Subsingleton (Rb ⧸ Ideal.span {πRb}) :=
        Ideal.Quotient.subsingleton_iff.2 (Ideal.span_singleton_eq_top.2 hu)
      have h1 : (1 : R) ∈ Ideal.span {πR} := by rw [← he1k, RingHom.mem_ker]; exact Subsingleton.elim _ _
      have h2 : ιJ 1 = 0 := by rw [← RingHom.mem_ker, hιJk]; exact h1
      rw [map_one, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem] at h2
      exact (Ideal.eq_top_iff_one _).2 h2
    have htop : Ideal.span {q C.monomial} = ⊤ :=
      (Ideal.eq_top_iff_one _).2 (by have h1 := hJq 1 (by rw [hJ]; trivial); rwa [map_one] at h1)
    have hq1 : (1 : S ⧸ Ideal.span {(p : S)}) = 0 := by
      refine hSp.toIsHausdorff.haus 1 fun k => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.smodEq_pow_smul_top_iff_sub_mem _ k _ _).2 ?_
      rw [sub_zero, htop, Ideal.top_pow]; trivial
    have _ : Subsingleton (S ⧸ Ideal.span {(p : S)}) := subsingleton_of_zero_eq_one hq1.symm
    let ιb : Rb →+* S ⧸ Ideal.span {(p : S)} :=
      { toFun := fun _ => 0, map_one' := Subsingleton.elim _ _, map_mul' := fun _ _ => Subsingleton.elim _ _,
        map_zero' := rfl, map_add' := fun _ _ => Subsingleton.elim _ _ }
    refine ⟨ιb, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _, fun m => ⟨fun _ => ⟨0, 0, Subsingleton.elim _ _⟩,
      fun x _ => ⟨(↑hu.unit⁻¹ : Rb) ^ m * x, ?_⟩⟩, fun _ _ _ _ _ _ _ => ?_⟩
    · rw [← mul_assoc, ← mul_pow, IsUnit.mul_val_inv, one_pow, one_mul]
    · show _ ∈ J; rw [hJ]; trivial
  · obtain ⟨B, _, _, o, hBc, hreg, hBm⟩ := hC Rb πRb hπ0 hu
    have hJne : J ≠ ⊤ := fun h => hu (hunit_of_J h)
    have hpne : Ideal.span {(p : S)} ≠ ⊤ := fun h => hJne (top_le_iff.1 (h ▸ hpJ))
    have _ : CharP (S ⧸ Ideal.span {(p : S)}) p :=
      CharP.quotient S p (mem_nonunits_iff.2 fun hu' => hpne (Ideal.span_singleton_eq_top.2 hu'))
    let qJ : S ⧸ Ideal.span {(p : S)} →+* S ⧸ J := Ideal.Quotient.factor hpJ
    have hcomap : Ideal.span {πRb} ≤ (Ideal.span {o πRb}).comap o := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact Ideal.subset_span rfl
    let oq : Rb ⧸ Ideal.span {πRb} →+* B ⧸ Ideal.span {o πRb} := Ideal.quotientMap _ o hcomap
    have hoq : ∀ x, oq (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (o x) := fun x => Ideal.quotientMap_mk
    have hoqinj : ∀ z, oq z = 0 → z = 0 := by
      intro z hz
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [hoq, Ideal.Quotient.eq_zero_iff_mem] at hz
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hz
      obtain ⟨w, hw⟩ := (hBm 1).2 x ⟨c, by rw [← hc, pow_one, mul_comm]⟩
      rw [Ideal.Quotient.eq_zero_iff_mem, hw, pow_one]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    let φ0 : S ⧸ Ideal.span {(p : S)} →+* B ⧸ Ideal.span {o πRb} := oq.comp (e1b.comp (κ1.symm.toRingHom.comp qJ))
    have hφ0 : ∀ s, φ0 (q s) = oq (e1b (κ1.symm (Ideal.Quotient.mk J s))) := fun s => rfl
    have hφ0s : Function.Surjective φ0 := by
      intro z
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨x, y, hxy⟩ := (hBm 1).1 b
      obtain ⟨xr, hxr⟩ := he1s (Ideal.Quotient.mk _ x)
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (ι xr)
      refine ⟨q s, ?_⟩
      rw [hφ0, hκ1s xr s hs.symm, he1b, hxr, hoq, Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton'.2 ⟨-y, by rw [pow_one] at hxy; linear_combination hxy⟩
    have hker : ∀ z, φ0 z = 0 → z ∈ Ideal.span {q C.monomial} := by
      intro z hz
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [hφ0] at hz
      have h1 := he1binj _ (hoqinj _ hz)
      rw [map_eq_zero_iff _ κ1.symm.injective, Ideal.Quotient.eq_zero_iff_mem] at h1
      exact hJq s h1
    have hcompat : ∀ l, Ideal.Quotient.mk (Ideal.span {o πRb}) (o (xb l)) = φ0 (q (C.coord l)) := by
      intro l
      obtain ⟨a, ha, y, hy⟩ := hcomp l
      have h1 : Ideal.Quotient.mk J (C.coord l) = ιJ a := by
        have h := congrArg (Ideal.Quotient.factor hFFJ) hy
        rw [map_sub, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk,
          Ideal.Quotient.eq_zero_iff_mem.2 (J.mul_mem_right _ hxJ), sub_eq_zero] at h
        exact h
      rw [hφ0, h1, ← hκ1, RingEquiv.symm_apply_apply, he1b, ha, hoq]
    obtain ⟨θ, hθ1, hθt⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.taylorLiftExists p (S ⧸ Ideal.span {(p : S)}) n (fun l => q (C.coord l)) C.fpair.2.2 B
      (Ideal.span {o πRb}) (Ideal.span {o πRb}) ⟨hBc, le_rfl, isAdicClosed_self _⟩ φ0 (fun l => o (xb l)) hcompat
    have hθφ : ∀ z, Ideal.Quotient.mk _ (θ z) = φ0 z := fun z => RingHom.congr_fun hθ1 z
    have hθt' : ∀ l, θ (q (C.coord l)) = o (xb l) := fun l => hθt l
    have hθx : θ (q C.monomial) = o πRb := by
      rw [show C.monomial = ∏ l, C.coord l ^ C.α l from rfl, map_prod, map_prod, hπxb, map_prod]
      exact Finset.prod_congr rfl fun l _ => by rw [map_pow, map_pow, map_pow, hθt' l]
    have hθinj : Function.Injective θ := by
      rw [injective_iff_map_eq_zero]
      have key : ∀ k : ℕ, ∀ z, θ z = 0 → z ∈ Ideal.span {q C.monomial} ^ k := by
        intro k
        induction k with
        | zero => intro z _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
        | succ k ih =>
          intro z hz
          have h1 : φ0 z = 0 := by rw [← hθφ, hz, map_zero]
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hker z h1)
          have hc0 : θ c = 0 := by
            apply hreg
            show o πRb * θ c = o πRb * 0
            rw [mul_zero, ← hθx, ← map_mul, mul_comm, hc, hz]
          rw [← hc, pow_succ]
          exact Ideal.mul_mem_mul (ih c hc0) (Ideal.subset_span rfl)
      intro z hz
      exact hSp.toIsHausdorff.haus z fun k => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.smodEq_pow_smul_top_iff_sub_mem _ k _ _).2 (by rw [sub_zero]; exact key k z hz)
    have hstep : ∀ b : B, ∃ z : S ⧸ Ideal.span {(p : S)}, ∃ b' : B, b = θ z + o πRb * b' := by
      intro b
      obtain ⟨z, hz⟩ := hφ0s (Ideal.Quotient.mk _ b)
      have h1 : Ideal.Quotient.mk (Ideal.span {o πRb}) (θ z) = Ideal.Quotient.mk _ b := by rw [hθφ, hz]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h1.symm)
      exact ⟨z, c, by linear_combination -hc⟩
    choose S1 B1 hS1B1 using hstep
    have _ : IsAdicComplete (Ideal.span {q C.monomial}) (S ⧸ Ideal.span {(p : S)}) := hSp
    have hθsurj : Function.Surjective θ := by
      intro b
      let bs : ℕ → B := fun k => B1^[k] b
      let f : ℕ → S ⧸ Ideal.span {(p : S)} := fun N => ∑ k ∈ Finset.range N, q C.monomial ^ k * S1 (bs k)
      have hf : ∀ N, b = θ (f N) + o πRb ^ N * bs N := by
        intro N
        induction N with
        | zero => simp [f, bs]
        | succ N ih =>
          have h1 : bs (N + 1) = B1 (bs N) := Function.iterate_succ_apply' B1 N b
          have h2 := hS1B1 (bs N)
          have h3 : θ (f (N + 1)) = θ (f N) + o πRb ^ N * θ (S1 (bs N)) := by
            show θ (∑ k ∈ Finset.range (N + 1), _) = θ (∑ k ∈ Finset.range N, _) + _
            rw [Finset.sum_range_succ, map_add, map_mul, map_pow, hθx]
          rw [h3, h1]
          linear_combination ih + o πRb ^ N * h2
      have hcau : ∀ {m N : ℕ}, m ≤ N → f m ≡ f N [SMOD (Ideal.span {q C.monomial} ^ m •
          (⊤ : Submodule (S ⧸ Ideal.span {(p : S)}) (S ⧸ Ideal.span {(p : S)})))] := by
        intro m N hmN
        rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.smodEq_pow_smul_top_iff_sub_mem]
        have e0 : f m - f N = -∑ k ∈ Finset.Ico m N, q C.monomial ^ k * S1 (bs k) := by
          show ∑ k ∈ Finset.range m, _ - ∑ k ∈ Finset.range N, _ = _
          rw [← Finset.sum_range_add_sum_Ico _ hmN]; ring
        rw [e0]
        refine neg_mem (Ideal.sum_mem _ fun k hk => ?_)
        refine Ideal.mul_mem_right _ _ ?_
        rw [Ideal.span_singleton_pow]
        exact Ideal.mem_span_singleton'.2 ⟨q C.monomial ^ (k - m), by
          rw [← pow_add, Nat.sub_add_cancel (Finset.mem_Ico.1 hk).1]⟩
      obtain ⟨L, hL⟩ := IsPrecomplete.prec' f hcau
      refine ⟨L, ?_⟩
      have hz : θ L - b = 0 := hBc.toIsHausdorff.haus _ fun N => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.smodEq_pow_smul_top_iff_sub_mem _ N _ _).2 (by
        rw [sub_zero]
        have e1' := hf N
        have h1 := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.smodEq_pow_smul_top_iff_sub_mem _ N _ _).1 (hL N)
        rw [Ideal.span_singleton_pow] at h1 ⊢
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
        have h3 : θ L - b = -θ (f N - L) - o πRb ^ N * bs N := by rw [map_sub]; linear_combination -e1'
        rw [h3, ← hc, map_mul, map_pow, hθx]
        exact Ideal.sub_mem _ ((Ideal.neg_mem_iff _).2 (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
          (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
      exact (sub_eq_zero.1 hz)
    let θe := RingEquiv.ofBijective θ ⟨hθinj, hθsurj⟩
    have hθe : ∀ z, θe z = θ z := fun z => rfl
    let ιb : Rb →+* S ⧸ Ideal.span {(p : S)} := θe.symm.toRingHom.comp o
    have hιb : ∀ x, θ (ιb x) = o x := fun x => by
      show θ (θe.symm (o x)) = o x; rw [← hθe, RingEquiv.apply_symm_apply]
    have hιbeq : ∀ x z, θ z = o x → ιb x = z := fun x z h => hθinj (by rw [hιb, h])
    refine ⟨ιb, hιbeq _ _ hθx, fun l => hιbeq _ _ (hθt' l), fun m => ⟨fun s => ?_, fun x hx => ?_⟩, ?_⟩
    · obtain ⟨x, y, hxy⟩ := (hBm m).1 (θ (q s))
      obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (θe.symm y)
      refine ⟨x, w, hθinj ?_⟩
      rw [map_sub, hιb, hxy]
      simp only [map_mul, map_pow, hθx]
      rw [hw, ← hθe, RingEquiv.apply_symm_apply]
    · obtain ⟨y, hy⟩ := hx
      exact (hBm m).2 x ⟨θ (q y), by rw [← hιb x, hy]; simp only [map_mul, map_pow, hθx]⟩
    · intro x x' s sb hs hsb he
      show s - sb ∈ J
      have h1 : φ0 (q s) = Ideal.Quotient.mk _ (o x') := by rw [hφ0, hκ1s x s hs.symm, he1b, he, hoq]
      have h2 : φ0 (q sb) = Ideal.Quotient.mk _ (o x') := by rw [← hθφ, hsb, hιb]
      apply hqJ
      rw [map_sub]
      exact hker _ (by rw [map_sub, h1, h2, sub_self])

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
