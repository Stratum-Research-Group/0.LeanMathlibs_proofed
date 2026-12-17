import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.Monomials
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.SaturatedMonoidAlgebras
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceIdealPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialSpanOfSetSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.IntegerLocalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrimeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.HeightOnePrimes

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable (R : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ))
  (hQR : ∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ R) (P : Ideal R) [hP : P.IsPrime]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime : AddSubmonoid (Fin r → ℤ) where
  carrier := {q | q ∈ Q ∧ ∀ x : R, (x : K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q → x ∉ P}
  zero_mem' := ⟨Q.zero_mem, fun x hx hxP => by
    have hx1 : x = 1 := Subtype.ext (by rw [hx]; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial])
    exact hP.ne_top ((Ideal.eq_top_iff_one P).2 (hx1 ▸ hxP))⟩
  add_mem' := by
    rintro a b ⟨haQ, ha⟩ ⟨hbQ, hb⟩
    refine ⟨Q.add_mem haQ hbQ, fun x hx hxP => ?_⟩
    have hx' : x = (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a, hQR a haQ⟩ : R) * ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e b, hQR b hbQ⟩ :=
      Subtype.ext (by rw [hx]; show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (a + b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e b; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_add e a b)
    rw [hx'] at hxP
    rcases hP.mem_or_mem hxP with h | h
    · exact ha _ rfl h
    · exact hb _ rfl h

variable {R e Q hQR P}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.mem_faceOfPrime {q : Fin r → ℤ} :
    q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime R e Q hQR P ↔ q ∈ Q ∧ ∀ x : R, (x : K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q → x ∉ P := Iff.rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime_le : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime R e Q hQR P ≤ Q := fun _ h => h.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.not_mem_faceOfPrime_iff {q : Fin r → ℤ} (hq : q ∈ Q) :
    q ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime R e Q hQR P ↔ (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q, hQR q hq⟩ : R) ∈ P := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.mem_faceOfPrime]
  constructor
  · intro h
    by_contra hn
    exact h ⟨hq, fun x hx hxP => hn (by
      have hxe : x = ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q, hQR q hq⟩ := Subtype.ext hx
      rwa [hxe] at hxP)⟩
  · rintro h ⟨-, h'⟩
    exact h' _ rfl h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime_isFace : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime R e Q hQR P → a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime R e Q hQR P := by
  intro a ha b hb hab
  by_contra h
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.not_mem_faceOfPrime_iff ha] at h
  have h2 : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (a + b), hQR _ (Q.add_mem ha hb)⟩ : R) ∈ P := by
    have hm : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (a + b), hQR _ (Q.add_mem ha hb)⟩ : R) =
        (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a, hQR a ha⟩ : R) * ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e b, hQR b hb⟩ :=
      Subtype.ext (by show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (a + b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e b; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_add e a b)
    rw [hm]; exact P.mul_mem_right _ h
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.not_mem_faceOfPrime_iff (Q.add_mem ha hb)).2 h2 hab

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.mem_faceOfPrime_of_isUnitIn : ∀ a ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a) → a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime R e Q hQR P := by
  intro a ha hu
  by_contra h
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.not_mem_faceOfPrime_iff ha] at h
  have hunit : IsUnit (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a, hQR a ha⟩ : R) := by
    have h1 : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a, hQR a ha⟩ : R) * ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a)⁻¹, hu.2.2⟩ = 1 :=
      Subtype.ext (by show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a * (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a)⁻¹ = 1; exact mul_inv_cancel₀ hu.2.1)
    exact ⟨⟨_, _, h1, (mul_comm _ _).trans h1⟩, rfl⟩
  exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h hunit)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.span_monomials_outside_face_le : Ideal.span {x : R | ∃ a ∈ Q, a ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime R e Q hQR P ∧ (x : K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a} ≤ P := by
  rw [Ideal.span_le]
  rintro x ⟨a, ha, haF, hx⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.not_mem_faceOfPrime_iff ha] at haF
  have hxe : x = ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a, hQR a ha⟩ := Subtype.ext hx
  rw [hxe]; exact haF

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime_saturated (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) :
    ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime R e Q hQR P → a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime R e Q hQR P := by
  intro a n hn h
  have haQ : a ∈ Q := hsat a n hn (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime_le h)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [succ_nsmul'] at h
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime_isFace a haQ _ (Q.nsmul_mem haQ m) h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime_fg (hfg : Q.FG) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime R e Q hQR P).FG := by
  classical
  obtain ⟨s, hs⟩ := AddSubmonoid.isAddFG_iff.1 hfg
  refine AddSubmonoid.isAddFG_iff.2 ⟨s.filter (fun x => x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime R e Q hQR P), le_antisymm ?_ ?_⟩
  · rw [AddSubmonoid.closure_le]
    intro x hx
    exact (Finset.mem_filter.1 hx).2
  · intro q hq
    have hqs : q ∈ AddSubmonoid.closure (s : Set (Fin r → ℤ)) := hs ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime_le hq
    revert hq
    induction hqs using AddSubmonoid.closure_induction with
    | mem x hx =>
      intro hxF
      exact AddSubmonoid.subset_closure (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_coe.1 hx, hxF⟩))
    | zero => intro _; exact AddSubmonoid.zero_mem _
    | add x y hx hy ihx ihy =>
      intro hxy
      have hxQ : x ∈ Q := hs ▸ hx
      have hyQ : y ∈ Q := hs ▸ hy
      refine AddSubmonoid.add_mem _ (ihx (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime_isFace x hxQ y hyQ hxy)) (ihy ?_)
      rw [add_comm] at hxy
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime_isFace y hyQ x hxQ hxy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.interior_not_mem_faceOfPrime {α q : Fin r → ℤ} (hα : α ∈ Q) (hαF : α ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime R e Q hQR P)
    (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q q) : q ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime R e Q hQR P := by
  intro hqF
  obtain ⟨n, hn⟩ := hq.2 α hα
  have h1 : α + (n • q - α) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime R e Q hQR P := by
    rw [add_sub_cancel]; exact AddSubmonoid.nsmul_mem _ hqF n
  exact hαF (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime_isFace α hα _ hn h1)

end

end

section

section
variable (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K]
  {A : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monomial_mem_localRing (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) {R : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K} (hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) :
    ∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ R := fun _ hq => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.unitMonomial_mem_of_mem_spec T hR hq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.boundary_monomial_mem_of_mem (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) {R : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K} (hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) (f' : K)
    (hrad : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {f'}) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α}) (P : Ideal R) [hP : P.IsPrime]
    (hf : ∃ hf : f' ∈ R, (⟨f', hf⟩ : R) ∈ P) :
    (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monomial_mem_localRing p T hR α T.αint.1⟩ : R) ∈ P := by
  obtain ⟨hfR, hfP⟩ := hf
  have hαR := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monomial_mem_localRing p T hR α T.αint.1
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {f'}) := by rw [hrad]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.self_mem_radical_singleton hαR
  obtain ⟨-, n, hn⟩ := h1
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.span_span_singleton_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.mem_span_singleton_iff] at hn
  obtain ⟨c, hc, hcn⟩ := hn
  apply hP.mem_of_pow_mem n
  have hpow : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α, hαR⟩ : R) ^ n = ⟨c, hc⟩ * ⟨f', hfR⟩ := Subtype.ext (by
    rw [SubmonoidClass.coe_pow]; exact hcn)
  rw [hpow]; exact P.mul_mem_left _ hfP

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.height_one_prime_eq_span_monomials (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) {R : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K} (hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) (P : Ideal R)
    [hP : P.IsPrime] (hht : P.height = 1)
    (hαP : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monomial_mem_localRing p T hR α T.αint.1⟩ : R) ∈ P) :
    P = Ideal.span {x : R | ∃ a ∈ Q, a ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime R e Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monomial_mem_localRing p T hR) P ∧ (x : K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a} := by
  set F := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime R e Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monomial_mem_localRing p T hR) P
  set I := Ideal.span {x : R | ∃ a ∈ Q, a ∉ F ∧ (x : K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a}
  have hnu : ¬ IsUnit (p : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.mixedBase_intLocalizationAtPrime p).1.not_isUnit
  have hPU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) p := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast; rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.maximalIdeal_intLocalizationAtPrime_eq_span]; infer_instance
  have hIp : I.IsPrime := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.toricChartFaceIdealPrime_of_charZero (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K A p Q e α Fact.out hnu hPU T R hR F
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime_le _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime_isFace _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.mem_faceOfPrime_of_isUnitIn
  have hle : I ≤ P := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.span_monomials_outside_face_le
  have hαF : α ∉ F := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.not_mem_faceOfPrime_iff T.αint.1).2 hαP
  have hαI : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monomial_mem_localRing p T hR α T.αint.1⟩ : R) ∈ I :=
    Ideal.subset_span ⟨α, T.αint.1, hαF, rfl⟩
  by_contra hne
  have hlt : I < P := lt_of_le_of_ne hle (Ne.symm hne)
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [hht] at h1
  have h0 : I.height = 0 := by
    revert h1
    generalize I.height = m
    intro h1
    induction m using ENat.recTopCoe with
    | top => simp at h1
    | coe m => norm_cast at h1 ⊢; omega
  rw [Ideal.height_eq_zero_iff_eq_bot] at h0
  rw [h0, Ideal.mem_bot] at hαI
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_ne_zero e α (congrArg Subtype.val hαI)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.HeightOnePrimes
