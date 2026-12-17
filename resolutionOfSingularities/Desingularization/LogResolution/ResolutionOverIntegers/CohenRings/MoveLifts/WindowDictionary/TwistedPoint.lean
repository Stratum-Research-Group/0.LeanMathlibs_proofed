import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.GradedTwist
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem le_localizationAt (A : Subalgebra Λ K) (P : Ideal A) : A ≤ localizationAt A P := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem coe_ne_zero_of_not_mem {A : Subalgebra Λ K} {P : Ideal A} {b : A} (hb : b ∉ P) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem mem_localizationAt_iff {A : Subalgebra Λ K} {P : Ideal A} (hp : P.IsPrime) {x : K} :
    x ∈ localizationAt A P ↔ ∃ a b : A, b ∉ P ∧ x = a / b := by
  have h1 : (1 : A) ∉ P := (Ideal.ne_top_iff_one P).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap Λ A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A P a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem isUnit_localizationAt_of_not_mem {A : Subalgebra Λ K} {P : Ideal A} {b : A} (hb : b ∉ P) : IsUnitIn (localizationAt A P) (b : K) :=
  ⟨le_localizationAt _ P b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

theorem isLocalization_atPrime_localizationAt {A : Subalgebra Λ K} {P : Ideal A} (hp : P.IsPrime) :
    @IsLocalization.AtPrime A _ (localizationAt A P) _ (Subalgebra.inclusion (le_localizationAt A P)).toRingHom.toAlgebra P hp := by
  let _ : Algebra A (localizationAt A P) := (Subalgebra.inclusion (le_localizationAt A P)).toRingHom.toAlgebra
  refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} e => ⟨1, ?_⟩⟩⟩
  · have u := isUnit_localizationAt_of_not_mem y.2
    exact IsUnit.of_mul_eq_one ⟨_, u.2.2⟩ (Subtype.ext (mul_inv_cancel₀ u.2.1))
  · obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 z.2
    refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
    show (z : K) * b = a
    rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
  · rw [show a = b from Subtype.ext (congrArg Subtype.val e :)]
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
variable {j : ℕ} (G : TorusGrading k K j) (P : UntiltPoint Vp k K t) (χ : (Fin j → ℤ) → UntiltField Vp P.ξ)
variable [IsDomain (UntiltRing Vp P.ξ)] (B : Subalgebra k K) (hB : G.IsHomogeneous B) (hBP : B ≤ P.R)
  (hχ : ∀ l m, χ (l + m) = χ l * χ m) (hχ0 : χ 0 = 1)

noncomputable def twistKer : Ideal B := RingHom.ker (twistRingHom G P χ B hB hBP hχ hχ0)

instance instIsPrimeTwistKer : (twistKer G P χ B hB hBP hχ hχ0).IsPrime := RingHom.ker_isPrime _

theorem twist_ne_zero_of_not_mem {b : B} (hb : b ∉ twistKer G P χ B hB hBP hχ hχ0) : twist G P χ b ≠ 0 := fun h => hb h

noncomputable def twistLocalization : localizationAt B (twistKer G P χ B hB hBP hχ hχ0) →+* UntiltField Vp P.ξ :=
  letI : Algebra B (localizationAt B (twistKer G P χ B hB hBP hχ hχ0)) :=
    (Subalgebra.inclusion (le_localizationAt B (twistKer G P χ B hB hBP hχ hχ0))).toRingHom.toAlgebra
  haveI := isLocalization_atPrime_localizationAt (instIsPrimeTwistKer G P χ B hB hBP hχ hχ0)
  IsLocalization.lift (M := (twistKer G P χ B hB hBP hχ hχ0).primeCompl)
    (g := twistRingHom G P χ B hB hBP hχ hχ0) (fun y => (twist_ne_zero_of_not_mem G P χ B hB hBP hχ hχ0 y.2).isUnit)

theorem localizedTwist_coe (b : B) : twistLocalization G P χ B hB hBP hχ hχ0 ⟨b, le_localizationAt B _ b.2⟩ = twist G P χ b := by
  let _ : Algebra B (localizationAt B (twistKer G P χ B hB hBP hχ hχ0)) :=
    (Subalgebra.inclusion (le_localizationAt B (twistKer G P χ B hB hBP hχ hχ0))).toRingHom.toAlgebra
  have := isLocalization_atPrime_localizationAt (instIsPrimeTwistKer G P χ B hB hBP hχ hχ0)
  exact IsLocalization.lift_eq (M := (twistKer G P χ B hB hBP hχ hχ0).primeCompl) _ b

theorem localizedTwist_mul_twist_eq (x : localizationAt B (twistKer G P χ B hB hBP hχ hχ0)) (a b : B)
    (e : (x : K) * b = a) : twistLocalization G P χ B hB hBP hχ hχ0 x * twist G P χ b = twist G P χ a := by
  have e' : x * ⟨b, le_localizationAt B _ b.2⟩ = ⟨a, le_localizationAt B _ a.2⟩ := Subtype.ext e
  rw [← localizedTwist_coe G P χ B hB hBP hχ hχ0 b, ← localizedTwist_coe G P χ B hB hBP hχ hχ0 a, ← map_mul, e']

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
variable {j : ℕ} (G : TorusGrading k K j) (P : UntiltPoint Vp k K t) (χ : (Fin j → ℤ) → UntiltField Vp P.ξ)
variable [IsDomain (UntiltRing Vp P.ξ)] (B : Subalgebra k K) (hB : G.IsHomogeneous B) (hBP : B ≤ P.R)
  (hχ : ∀ l m, χ (l + m) = χ l * χ m) (hχ0 : χ 0 = 1)

theorem localizedTwist_algebraMap (c : k) : twistLocalization G P χ B hB hBP hχ hχ0 (algebraMap k (localizationAt B (twistKer G P χ B hB hBP hχ hχ0)) c) =
    P.η (algebraMap k P.R c) := by
  have e : (algebraMap k (localizationAt B (twistKer G P χ B hB hBP hχ hχ0)) c) =
      ⟨((algebraMap k B c : B) : K), le_localizationAt B _ (algebraMap k B c).2⟩ := Subtype.ext rfl
  rw [e, localizedTwist_coe, ← twistRingHom_apply G P χ B hB hBP hχ hχ0]
  exact twistRingHom_algebraMap G P χ B hB hBP hχ hχ0 c

theorem localizedTwist_eq_zero_iff (x : localizationAt B (twistKer G P χ B hB hBP hχ hχ0)) :
    twistLocalization G P χ B hB hBP hχ hχ0 x = 0 ↔ ¬ IsUnitIn (localizationAt B (twistKer G P χ B hB hBP hχ hχ0)) (x : K) := by
  obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff (instIsPrimeTwistKer G P χ B hB hBP hχ hχ0)).1 x.2
  have hxb : (x : K) * b = a := by rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
  have key := localizedTwist_mul_twist_eq G P χ B hB hBP hχ hχ0 x a b hxb
  have htb := twist_ne_zero_of_not_mem G P χ B hB hBP hχ hχ0 hb
  constructor
  · intro h0 hU
    have e1 : x * ⟨(x : K)⁻¹, hU.2.2⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hU.2.1)
    have e2 := congrArg (twistLocalization G P χ B hB hBP hχ hχ0) e1
    rw [map_mul, map_one, h0, zero_mul] at e2
    exact zero_ne_one e2
  · intro hnU
    by_contra h0
    have ha : a ∉ twistKer G P χ B hB hBP hχ hχ0 := by
      intro ha
      apply h0
      have e3 : twist G P χ a = 0 := (RingHom.mem_ker).1 ha
      rw [e3] at key
      exact (mul_eq_zero.1 key).resolve_right htb
    apply hnU
    refine ⟨x.2, ?_, ?_⟩
    · rw [e]; exact div_ne_zero (coe_ne_zero_of_not_mem ha) (coe_ne_zero_of_not_mem hb)
    · rw [e, inv_div]; exact (mem_localizationAt_iff (instIsPrimeTwistKer G P χ B hB hBP hχ hχ0)).2 ⟨b, a, ha, rfl⟩

noncomputable def twistedPoint : UntiltPoint Vp k K t where
  ξ := P.ξ
  dist := P.dist
  R := localizationAt B (twistKer G P χ B hB hBP hχ hχ0)
  η := twistLocalization G P χ B hB hBP hχ hχ0
  ker := localizedTwist_eq_zero_iff G P χ B hB hBP hχ hχ0
  adm := fun i => by rw [localizedTwist_algebraMap]; exact P.adm i
  bdd := fun c => by rw [localizedTwist_algebraMap]; exact P.bdd c

theorem le_twistedPoint_support : B ≤ (twistedPoint G P χ B hB hBP hχ hχ0).R := le_localizationAt B _

theorem twistedPoint_eval_eq_twist {x : K} (hx : x ∈ B) (h : x ∈ (twistedPoint G P χ B hB hBP hχ hχ0).R) :
    (twistedPoint G P χ B hB hBP hχ hχ0).η ⟨x, h⟩ = twist G P χ x :=
  localizedTwist_coe G P χ B hB hBP hχ hχ0 ⟨x, hx⟩

theorem twistedPoint_eval_of_mem_piece {u : Fin j → ℤ} {f : K} (hf : f ∈ G.pc u) (hP : f ∈ P.R)
    (hg : f ∈ (twistedPoint G P χ B hB hBP hχ hχ0).R) :
    (twistedPoint G P χ B hB hBP hχ hχ0).η ⟨f, hg⟩ = χ u * P.η ⟨f, hP⟩ := by
  obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff (instIsPrimeTwistKer G P χ B hB hBP hχ hχ0)).1 hg
  have hxb : f * b = a := by rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
  have key := localizedTwist_mul_twist_eq G P χ B hB hBP hχ hχ0 ⟨f, hg⟩ a b hxb
  have hbM := mem_gradedSupport_of_isHomogeneous G P hB hBP b.2
  have hfM : f ∈ homogeneousPiece G P u := ⟨hf, hP⟩
  have e2 : twist G P χ a = χ u * P.η ⟨f, hP⟩ * twist G P χ b := by
    rw [← hxb, twist_mul G P χ hχ (homogeneousPiece_le_gradedSupport G P u hfM) hbM, twist_of_mem_homogeneousPiece G P χ hfM]
  have htb := twist_ne_zero_of_not_mem G P χ B hB hBP hχ hχ0 hb
  show (twistLocalization G P χ B hB hBP hχ hχ0 ⟨f, hg⟩ : UntiltField Vp P.ξ) = _
  exact mul_right_cancel₀ htb (key.trans e2)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization
