import Desingularization.FunctorialResolution.FormalTubes.Rigidity.NormBalls
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

namespace CompletionLifts

lemma mem_span_pow_smul_top_iff {S : Type*} [CommRing S] (s : S) (n : ℕ) (x : S) :
    x ∈ ((Ideal.span {s}) ^ n • ⊤ : Submodule S S) ↔ x ∈ Ideal.span {s ^ n} := by
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]

lemma eq_of_isHausdorff {S : Type*} [CommRing S] {s : S} (hS : IsHausdorff (Ideal.span {s}) S) {x y : S}
    (h : ∀ n, x - y ∈ Ideal.span {s ^ n}) : x = y := by
  refine sub_eq_zero.mp (hS.haus' (x - y) fun n => ?_)
  rw [SModEq.zero, mem_span_pow_smul_top_iff]
  exact h n

lemma map_mem_span_pow {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {a x : R} (n : ℕ)
    (h : x ∈ Ideal.span {a ^ n}) : f x ∈ Ideal.span {f a ^ n} := by
  rw [Ideal.mem_span_singleton] at h ⊢
  rw [← map_pow]
  exact map_dvd f h

def BijectiveModPow {B C : Type*} [CommRing B] [CommRing C] (θ : B →+* C) (tB : B) : Prop :=
  ∀ n : ℕ, (∀ x : C, ∃ b : B, x - θ b ∈ Ideal.span {θ tB ^ n}) ∧
    ∀ b : B, θ b ∈ Ideal.span {θ tB ^ n} → b ∈ Ideal.span {tB ^ n}

section

variable {B C S : Type*} [CommRing B] [CommRing C] [CommRing S] (θ : B →+* C) (tB : B) (f : B →+* S)

lemma lift_unique_of_bijectiveModPow (hθ : BijectiveModPow θ tB) (hS : IsHausdorff (Ideal.span {f tB}) S)
    (ψ₁ ψ₂ : C →+* S) (h₁ : ψ₁.comp θ = f) (h₂ : ψ₂.comp θ = f) : ψ₁ = ψ₂ := by
  ext x
  refine eq_of_isHausdorff hS fun n => ?_
  obtain ⟨b, hb⟩ := (hθ n).1 x
  have e₁ : ψ₁ (θ b) = f b := by rw [← h₁]; rfl
  have e₂ : ψ₂ (θ b) = f b := by rw [← h₂]; rfl
  have m₁ := map_mem_span_pow ψ₁ n hb
  have m₂ := map_mem_span_pow ψ₂ n hb
  rw [← RingHom.comp_apply ψ₁ θ, h₁] at m₁
  rw [← RingHom.comp_apply ψ₂ θ, h₂] at m₂
  have : ψ₁ x - ψ₂ x = ψ₁ (x - θ b) - ψ₂ (x - θ b) := by
    rw [map_sub, map_sub, e₁, e₂]; ring
  rw [this]
  exact Ideal.sub_mem _ m₁ m₂

lemma exists_lift_of_bijectiveModPow (hθ : BijectiveModPow θ tB) (hS : IsAdicComplete (Ideal.span {f tB}) S) :
    ∃ ψ : C →+* S, ψ.comp θ = f := by
  have hI : ∀ {m n : ℕ}, m ≤ n → Ideal.span {f tB ^ n} ≤ Ideal.span {f tB ^ m} := fun h =>
    Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ h)
  have hIθ : ∀ {m n : ℕ}, m ≤ n → Ideal.span {θ tB ^ n} ≤ Ideal.span {θ tB ^ m} := fun h =>
    Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ h)
  
  have close : ∀ {x : C} {m n : ℕ} {b c : B}, m ≤ n → x - θ b ∈ Ideal.span {θ tB ^ m} →
      x - θ c ∈ Ideal.span {θ tB ^ n} → f b - f c ∈ Ideal.span {f tB ^ m} := by
    intro x m n b c hmn hb hc
    have h1 : θ (c - b) ∈ Ideal.span {θ tB ^ m} := by
      have : θ (c - b) = (x - θ b) - (x - θ c) := by rw [map_sub]; ring
      rw [this]; exact Ideal.sub_mem _ hb (hIθ hmn hc)
    have h2 := map_mem_span_pow f m ((hθ m).2 _ h1)
    have : f b - f c = -f (c - b) := by rw [map_sub]; ring
    rw [this]; exact neg_mem h2
  have lim : ∀ x : C, ∃ L : S, ∀ (n : ℕ) (b : B), x - θ b ∈ Ideal.span {θ tB ^ n} →
      f b - L ∈ Ideal.span {f tB ^ n} := by
    intro x
    choose b hb using fun n => (hθ n).1 x
    obtain ⟨L, hL⟩ := hS.toIsPrecomplete.prec' (fun n => f (b n)) (fun {m n} hmn => by
      rw [SModEq.sub_mem, mem_span_pow_smul_top_iff]
      exact close hmn (hb m) (hb n))
    refine ⟨L, fun n c hc => ?_⟩
    have h1 : f c - f (b n) ∈ Ideal.span {f tB ^ n} := close le_rfl hc (hb n)
    have h2 : f (b n) - L ∈ Ideal.span {f tB ^ n} := by
      have := hL n
      rw [SModEq.sub_mem, mem_span_pow_smul_top_iff] at this
      exact this
    have : f c - L = (f c - f (b n)) + (f (b n) - L) := by ring
    rw [this]; exact Ideal.add_mem _ h1 h2
  choose ψ hψ using lim
  
  have uniq : ∀ {u v : S}, (∀ n, u - v ∈ Ideal.span {f tB ^ n}) → u = v := fun h =>
    eq_of_isHausdorff hS.toIsHausdorff h
  have approx : ∀ (x : C) (n : ℕ), ∃ b, x - θ b ∈ Ideal.span {θ tB ^ n} := fun x n => (hθ n).1 x
  have hθb : ∀ (b : B), ψ (θ b) = f b := by
    intro b
    refine uniq fun n => ?_
    have := hψ (θ b) n b (by rw [sub_self]; exact Ideal.zero_mem _)
    rw [← neg_mem_iff, neg_sub]; exact this
  refine ⟨{ toFun := ψ, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · rw [← map_one θ, hθb, map_one]
  · intro x y
    refine uniq fun n => ?_
    obtain ⟨b, hb⟩ := approx x n
    obtain ⟨c, hc⟩ := approx y n
    have hbc : x * y - θ (b * c) ∈ Ideal.span {θ tB ^ n} := by
      have : x * y - θ (b * c) = (x - θ b) * y + θ b * (x - x + (y - θ c)) := by rw [map_mul]; ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hb) (Ideal.mul_mem_left _ _ (by rw [sub_self, zero_add]; exact hc))
    have e1 := hψ _ n _ hbc
    have e2 := hψ _ n _ hb
    have e3 := hψ _ n _ hc
    have : ψ (x * y) - ψ x * ψ y = -(f (b * c) - ψ (x * y)) + (f b - ψ x) * f c + ψ x * (f c - ψ y) := by
      rw [map_mul]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.add_mem _ (neg_mem e1) (Ideal.mul_mem_right _ _ e2))
      (Ideal.mul_mem_left _ _ e3)
  · rw [← map_zero θ, hθb, map_zero]
  · intro x y
    refine uniq fun n => ?_
    obtain ⟨b, hb⟩ := approx x n
    obtain ⟨c, hc⟩ := approx y n
    have hbc : x + y - θ (b + c) ∈ Ideal.span {θ tB ^ n} := by
      have : x + y - θ (b + c) = (x - θ b) + (y - θ c) := by rw [map_add]; ring
      rw [this]; exact Ideal.add_mem _ hb hc
    have e1 := hψ _ n _ hbc
    have e2 := hψ _ n _ hb
    have e3 := hψ _ n _ hc
    have : ψ (x + y) - (ψ x + ψ y) = -(f (b + c) - ψ (x + y)) + (f b - ψ x) + (f c - ψ y) := by
      rw [map_add]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.add_mem _ (neg_mem e1) e2) e3
  · ext b
    exact hθb b

end

lemma bijectiveModPow_parameterCompletion (S : Type u) [CommRing S] (t : S) : BijectiveModPow (algebraMap S (ParameterCompletion S t)) t := by
  intro n
  refine ⟨fun x => ?_, fun s hs => ?_⟩
  · change AdicCompletion (Ideal.span {t}) S at x
    obtain ⟨s, hs⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval (Ideal.span {t}) S n x)
    refine ⟨s, ?_⟩
    have hker : x - AdicCompletion.of (Ideal.span {t}) S s ∈
        (Ideal.span {t} ^ n • ⊤ : Submodule S (AdicCompletion (Ideal.span {t}) S)) := by
      rw [AdicCompletion.pow_smul_top_eq_ker_eval ⟨{t}, by simp⟩, LinearMap.mem_ker, map_sub,
        AdicCompletion.eval_of, hs, sub_self]
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at hker
    obtain ⟨y, -, hy⟩ := hker
    rw [Ideal.mem_span_singleton]
    refine ⟨y, ?_⟩
    rw [← map_pow, ← Algebra.smul_def]
    exact hy.symm
  · rw [Ideal.mem_span_singleton] at hs
    obtain ⟨y, hy⟩ := hs
    rw [← Ideal.span_singleton_pow, ← Ideal.Quotient.eq_zero_iff_mem]
    have h1 := congrArg (AdicCompletion.evalₐ (Ideal.span {t}) n) hy
    have h2 : AdicCompletion.evalₐ (Ideal.span {t}) n (algebraMap S (ParameterCompletion S t) s) =
        Ideal.Quotient.mk _ s := AdicCompletion.evalₐ_of _ n s
    have h3 : AdicCompletion.evalₐ (Ideal.span {t}) n (algebraMap S (ParameterCompletion S t) t) =
        Ideal.Quotient.mk _ t := AdicCompletion.evalₐ_of _ n t
    rw [map_mul, map_pow, h2, h3, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) n),
      zero_mul] at h1
    exact h1

section

variable {R O : Type u} [CommRing R] [CommRing O] [IsDomain O] {s : R}

lemma ringHom_ext_subalgebra_localization (Sa : Subalgebra R (Localization.Away s)) (f : R →+* O) (hs : f s ≠ 0)
    (F₁ F₂ : Sa →+* O) (h₁ : F₁.comp (algebraMap R Sa) = f) (h₂ : F₂.comp (algebraMap R Sa) = f) :
    F₁ = F₂ := by
  ext x
  obtain ⟨n, a, h⟩ := IsLocalization.Away.surj s (x : Localization.Away s)
  have hx : x * algebraMap R Sa s ^ n = algebraMap R Sa a := Subtype.ext h
  have e : ∀ G : Sa →+* O, G.comp (algebraMap R Sa) = f → G x * f s ^ n = f a := by
    intro G hG
    have hc : ∀ r, G (algebraMap R Sa r) = f r := fun r => by rw [← hG]; rfl
    have := congrArg G hx
    rw [map_mul, map_pow, hc, hc] at this
    exact this
  exact mul_right_cancel₀ (pow_ne_zero n hs) ((e F₁ h₁).trans (e F₂ h₂).symm)

lemma pow_dvd_of_ringHom (Sa : Subalgebra R (Localization.Away s)) (α : Sa →+* O) (a : R) (n : ℕ)
    (hm : algebraMap R _ a * IsLocalization.Away.invSelf s ^ n ∈ Sa) :
    α (algebraMap R Sa s) ^ n ∣ α (algebraMap R Sa a) := by
  refine ⟨α ⟨_, hm⟩, ?_⟩
  rw [← map_pow, ← map_mul]
  congr 1
  apply Subtype.ext
  show algebraMap R (Localization.Away s) a = algebraMap R (Localization.Away s) s ^ n *
    (algebraMap R _ a * IsLocalization.Away.invSelf s ^ n)
  rw [mul_left_comm, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

lemma exists_lift_subalgebra_localization (Sa : Subalgebra R (Localization.Away s)) (f : R →+* O) (hs : f s ≠ 0)
    (hdiv : ∀ (a : R) (n : ℕ), algebraMap R _ a * IsLocalization.Away.invSelf s ^ n ∈ Sa → f s ^ n ∣ f a) :
    ∃ F : Sa →+* O, F.comp (algebraMap R Sa) = f := by
  classical
  let K := FractionRing O
  have hne : algebraMap O K (f s) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hs
  have hu : IsUnit ((algebraMap O K).comp f s) := isUnit_iff_ne_zero.mpr hne
  let g : Localization.Away s →+* K := IsLocalization.Away.lift s hu
  have hg : ∀ r, g (algebraMap R _ r) = algebraMap O K (f r) := fun r => IsLocalization.Away.lift_eq s hu r
  have key : ∀ x : Sa, ∃ c : O, g (x : Localization.Away s) = algebraMap O K c := by
    intro x
    obtain ⟨n, a, h⟩ := IsLocalization.Away.surj s (x : Localization.Away s)
    have hmem : algebraMap R _ a * IsLocalization.Away.invSelf s ^ n ∈ Sa := by
      rw [← h, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]; exact x.2
    obtain ⟨c, hc⟩ := hdiv a n hmem
    refine ⟨c, ?_⟩
    have h2 := congrArg g h
    rw [map_mul, map_pow, hg, hg, hc, map_mul, map_pow] at h2
    exact mul_right_cancel₀ (pow_ne_zero n hne) (h2.trans (mul_comm _ _))
  choose F hF using key
  have inj := IsFractionRing.injective O K
  refine ⟨{ toFun := F, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · exact inj (by simp only [← hF, OneMemClass.coe_one, map_one])
  · intro x y; exact inj (by simp only [← hF, MulMemClass.coe_mul, map_mul])
  · exact inj (by simp only [← hF, ZeroMemClass.coe_zero, map_zero])
  · intro x y; exact inj (by simp only [← hF, AddMemClass.coe_add, map_add])
  · ext r
    exact inj ((hF _).symm.trans (hg r))

end

lemma residue_eq_of_dvd_sub {κ : Type u} [Field κ] {t x y : HahnRing κ} (ht : hahnNorm t < 1) (h : t ∣ x - y) : residue x = residue y := by
  obtain ⟨c, hc⟩ := h
  have h0 : residue (x - y) = 0 := by
    rw [HahnNorm.residue_eq_zero_iff, hc, HahnNorm.hahnNorm_mul]
    calc hahnNorm t * hahnNorm c ≤ hahnNorm t * 1 :=
          mul_le_mul_of_nonneg_left (HahnNorm.hahnNorm_le_one c) (HahnNorm.hahnNorm_nonneg t)
      _ < 1 := by rw [mul_one]; exact ht
  rw [← sub_add_cancel x y, HahnNorm.residue_add, h0, zero_add]

lemma mem_integralClosure_of_mem {R L : Type*} [CommRing R] [CommRing L] [Algebra R L] (S : Subalgebra R L) {x : L}
    (hx : x ∈ S) : x ∈ integralClosure S L := by
  exact (integralClosure S L).algebraMap_mem ⟨x, hx⟩

lemma hahnArc_ext {k κ A : Type u} [Field k] [Field κ] [Algebra k κ] [CommRing A] [Algebra k A] {T : A}
    {P Q : HahnArc k κ A T} (h : P.toAlgHom = Q.toAlgHom) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

end CompletionLifts

open CompletionLifts

set_option maxHeartbeats 400000 in
theorem arcLiftToFittingChart_of_comparison {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] {F : GenericallySmoothFamily k B}
    (E : EtaleCoordinateChart F A) (M₄ M N : ℕ) (hT3 : AmbientChartCompletionComparison E M₄ M N) : ArcLiftToFittingChart E M₄ M N := by
  intro κ _ _ g J hg _ y hy
  obtain ⟨θ, hTS, hbij⟩ := hT3 g J hg
  dsimp only [EtaleCoordinateChart.IsTaylorShift] at hTS
  obtain ⟨hr, hTθ, hJ, hO, hmod⟩ := hTS
  obtain ⟨hy0, hydiv⟩ := hy
  
  obtain ⟨Fa, hFa⟩ := exists_lift_subalgebra_localization (E.ambientChartAt N M₄ M g J)
    (y.toAlgHom : A →+* HahnRing κ) hy0 (fun a n h => hydiv a n h)
  have hFa' : ∀ a, Fa (algebraMap A _ a) = y.toAlgHom a := fun a => RingHom.congr_fun hFa a
  set tB := algebraMap A (E.ambientChartAt N M₄ M g J) E.parameter with htB
  set P0 := algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) with hP0
  set t := P0 (E.chartParameter g J) with ht
  have hθt : θ tB = t := hTθ
  have hB : BijectiveModPow θ tB := by
    intro n
    rw [hθt]
    exact hbij n
  have hyT0 : y.toAlgHom E.parameter ≠ 0 := y.2
  have hyT1 : hahnNorm (y.toAlgHom E.parameter) < 1 := y.3
  have hC := HahnNorm.isAdicCompleteNonZeroDivisor_of_hahnNorm_lt_one hyT0 hyT1
  have hFtB : Fa tB = y.toAlgHom E.parameter := hFa' _
  have hS : IsAdicComplete (Ideal.span {Fa tB}) (HahnRing κ) := by rw [hFtB]; exact hC.2
  obtain ⟨ψ, hψ⟩ := exists_lift_of_bijectiveModPow θ tB Fa hB hS
  have hψθ : ∀ a, ψ (θ (algebraMap A _ a)) = y.toAlgHom a := fun a => by
    rw [← hFa' a]; exact RingHom.congr_fun hψ _
  have hψt : ψ t = y.toAlgHom E.parameter := by rw [← hθt, hψθ]
  let Cf : E.fittingChartAt g J →+* E.chartPolynomials g J := MvPolynomial.C
  let β : B →+* HahnRing κ := ((ψ.comp P0).comp Cf).comp (algebraMap B (E.fittingChartAt g J))
  have hβr : ∀ a, β (E.restriction a) = ψ (P0 (E.constantMap g J a)) := fun a => rfl
  have hdiff : ∀ a, y.toAlgHom E.parameter ∣ y.toAlgHom a - β (E.restriction a) := by
    intro a
    have h1 := map_dvd ψ (Ideal.mem_span_singleton.mp (hmod a))
    rw [RingHom.map_sub] at h1
    rw [← hψt, ← hψθ a, hβr]
    exact h1
  have hβT : β F.parameter = y.toAlgHom E.parameter := by
    rw [← E.restriction_parameter, hβr]
    exact hψt
  have hβk : ∀ r : k, β (algebraMap k B r) = algebraMap k _ r := by
    intro r
    rw [← E.restriction.commutes r, hβr, ← y.toAlgHom.commutes r, ← hψθ]
    exact congrArg ψ (hr r).symm
  let β' : B →ₐ[k] HahnRing κ := { β with commutes' := hβk }
  have hβ'T : β' F.parameter = y.toAlgHom E.parameter := hβT
  let Pe1 : HahnArc k κ B F.parameter := ⟨β', by rw [hβ'T]; exact hyT0, by rw [hβ'T]; exact hyT1⟩
  let Pe2 : Fin E.codim → HahnRing κ := fun j => ψ (P0 (MvPolynomial.X j))
  refine ⟨(Pe1, Pe2), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only [ExtendsOverSubalgebra]
    refine ⟨?_, fun b n hm => pow_dvd_of_ringHom (E.fittingChartAt g J) ((ψ.comp P0).comp Cf) b n hm⟩
    intro h0
    have hw : algebraMap B (Localization.Away (F.parameter * E.restriction (E.jacobianDet g J)))
        (F.parameter ^ F.fittingExponent * F.parameter) *
          IsLocalization.Away.invSelf (F.parameter * E.restriction (E.jacobianDet g J)) ^ 1 ∈
        E.fittingChartAt g J := by
      rw [pow_one]
      dsimp only [EtaleCoordinateChart.fittingChartAt, EtaleCoordinateChart.fittingChart]
      rw [Subalgebra.mem_restrictScalars]
      exact mem_integralClosure_of_mem _ (Algebra.subset_adjoin ⟨_, F.9, rfl⟩)
    have hd := pow_dvd_of_ringHom (E.fittingChartAt g J) ((ψ.comp P0).comp Cf) _ 1 hw
    rw [pow_one] at hd
    change β _ ∣ β _ at hd
    have h0' : β (F.parameter * E.restriction (E.jacobianDet g J)) = 0 := h0
    rw [h0', zero_dvd_iff, map_mul, map_pow, hβT] at hd
    exact mul_ne_zero (pow_ne_zero _ hyT0) hyT0 hd
  · exact hβT
  · intro a
    exact (residue_eq_of_dvd_sub hyT1 (hdiff a)).symm
  · intro j
    have := congrArg ψ (show θ (algebraMap A _ (E.coord (J j))) = P0 (E.constantMap g J (E.coord (J j))) +
      t ^ M * P0 (MvPolynomial.X j) from hJ j)
    rw [hψθ, RingHom.map_add, map_mul, map_pow, hψt] at this
    exact this
  · intro i hi
    have := congrArg ψ (show θ (algebraMap A _ (E.coord i)) = P0 (E.constantMap g J (E.coord i)) from hO i hi)
    rw [hψθ] at this
    exact this
  · rintro ⟨Q1, Q2⟩ ⟨⟨hq0, hqdiv⟩, hT', hres', hJ', hO'⟩
    obtain ⟨α', hα'⟩ := exists_lift_subalgebra_localization (E.fittingChartAt g J)
      (Q1.toAlgHom : B →+* HahnRing κ) hq0 (fun a n h => hqdiv a n h)
    have hα'' : ∀ b, α' (algebraMap B _ b) = Q1.toAlgHom b := fun b => RingHom.congr_fun hα' b
    let φ' : E.chartPolynomials g J →+* HahnRing κ := MvPolynomial.eval₂Hom α' Q2
    have hφ'c : ∀ a, φ' (E.constantMap g J a) = Q1.toAlgHom (E.restriction a) := fun a => by
      show MvPolynomial.eval₂Hom α' Q2 (MvPolynomial.C _) = _
      rw [MvPolynomial.eval₂Hom_C]
      exact hα'' _
    have hφ'X : ∀ j, φ' (MvPolynomial.X j) = Q2 j := fun j => MvPolynomial.eval₂Hom_X' _ _ j
    have hφ't : φ' (E.chartParameter g J) = y.toAlgHom E.parameter := by
      rw [← hT']
      exact (hφ'c E.parameter).trans (congrArg Q1.toAlgHom E.restriction_parameter)
    have hS' : IsAdicComplete (Ideal.span {φ' (E.chartParameter g J)}) (HahnRing κ) := by
      rw [hφ't]; exact hC.2
    obtain ⟨ψ', hψ'⟩ := exists_lift_of_bijectiveModPow (C := E.completedChartPolynomials g J) P0
      (E.chartParameter g J) φ' (bijectiveModPow_parameterCompletion _ _) hS'
    have hψ'P : ∀ z, ψ' (P0 z) = φ' z := fun z => RingHom.congr_fun hψ' z
    have hψ'c : ∀ a, ψ' (P0 (E.constantMap g J a)) = Q1.toAlgHom (E.restriction a) := fun a => by
      rw [hψ'P]; exact hφ'c a
    have hψ't : ψ' t = y.toAlgHom E.parameter := by rw [ht, hψ'P]; exact hφ't
    have hψ'X : ∀ j, ψ' (P0 (MvPolynomial.X j)) = Q2 j := fun j => by rw [hψ'P]; exact hφ'X j
    let g₁ : A →ₐ[k] HahnRing κ := { (ψ'.comp θ).comp (algebraMap A _) with
      commutes' := fun r => by
        show ψ' (θ (algebraMap A _ (algebraMap k A r))) = _
        rw [show θ (algebraMap A _ (algebraMap k A r)) = P0 (E.constantMap g J (algebraMap k A r)) from hr r,
          hψ'c, AlgHom.commutes, AlgHom.commutes] }
    have hg₁ : g₁ = y.toAlgHom := by
      apply Rigidity.eq_of_sameResidues E
      · show ψ' (θ tB) = _
        rw [hθt]
        exact hψ't
      · intro i
        show ψ' (θ (algebraMap A _ (E.coord i))) = _
        by_cases hi : i ∈ Set.range J
        · obtain ⟨j, rfl⟩ := hi
          rw [show θ (algebraMap A _ (E.coord (J j))) = P0 (E.constantMap g J (E.coord (J j))) +
            t ^ M * P0 (MvPolynomial.X j) from hJ j, RingHom.map_add, map_mul, map_pow, hψ'c, hψ't, hψ'X]
          exact (hJ' j).symm
        · rw [show θ (algebraMap A _ (E.coord i)) = P0 (E.constantMap g J (E.coord i)) from hO i hi, hψ'c]
          exact (hO' i hi).symm
      · intro a
        show residue (ψ' (θ (algebraMap A _ a))) = _
        have h1 := map_dvd ψ' (Ideal.mem_span_singleton.mp (hmod a))
        rw [RingHom.map_sub, hψ't] at h1
        change y.toAlgHom E.parameter ∣ ψ' (θ (algebraMap A _ a)) - ψ' (P0 (E.constantMap g J a)) at h1
        rw [hψ'c] at h1
        rw [residue_eq_of_dvd_sub hyT1 h1]
        exact hres' a
    have hψ'θ : ψ'.comp θ = Fa := by
      apply ringHom_ext_subalgebra_localization (E.ambientChartAt N M₄ M g J)
        (y.toAlgHom : A →+* HahnRing κ) hy0
      · exact RingHom.ext fun a => AlgHom.congr_fun hg₁ a
      · exact hFa
    have hψ'ψ : ψ' = ψ := lift_unique_of_bijectiveModPow θ tB Fa hB hS.toIsHausdorff ψ' ψ hψ'θ hψ
    refine Prod.ext (hahnArc_ext (AlgHom.ext fun b => ?_)) (funext fun j => ?_)
    · show Q1.toAlgHom b = ψ (P0 (Cf (algebraMap B _ b)))
      rw [← hψ'ψ, hψ'P, ← hα'' b]
      exact (MvPolynomial.eval₂Hom_C _ _ _).symm
    · show Q2 j = ψ (P0 (MvPolynomial.X j))
      rw [← hψ'ψ, hψ'X]

end Desingularization.FunctorialResolution.FormalTubes
