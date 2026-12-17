import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocallyTrivialOverCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ localizationAt A p :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem mem_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = a / b := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A p a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem isUnitIn_localizationAt {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) :
    IsUnitIn (localizationAt A p) (b : K) :=
  ⟨le_localizationAt _ p b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

theorem not_isUnitIn_localizationAt_of_mem {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {a : A} (ha : a ∈ p) :
    ¬ IsUnitIn (localizationAt A p) (a : K) := by
  intro hu
  obtain ⟨c, d, hd, e⟩ := (mem_localizationAt_iff hp).1 hu.2.2
  apply hd
  have : (d : K) = a * c := by
    rw [eq_div_iff (coe_ne_zero_of_not_mem hd)] at e
    rw [← e, ← mul_assoc, mul_inv_cancel₀ hu.2.1, one_mul]
  rw [show d = a * c from Subtype.ext (by rw [this]; rfl)]
  exact p.mul_mem_right _ ha

theorem isLocalRing_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) :
    IsLocalRing (localizationAt A p) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 x.2
  have unit_of : ∀ c : A, c ∉ p → ∀ y : localizationAt A p, (y : K) = c / b → IsUnit y := by
    intro c hc y hy
    refine IsUnit.of_mul_eq_one ⟨(b : K) / c, (mem_localizationAt_iff hp).2 ⟨b, c, hc, rfl⟩⟩ (Subtype.ext ?_)
    show (y : K) * (b / c) = 1
    rw [hy, div_mul_div_comm, mul_comm, div_self (mul_ne_zero (coe_ne_zero_of_not_mem hb) (coe_ne_zero_of_not_mem hc))]
  by_cases ha : a ∈ p
  · right
    refine unit_of (b - a) (fun h => hb (by simpa using p.add_mem h ha)) _ ?_
    rw [Subalgebra.coe_sub, Subalgebra.coe_one, e]
    push_cast
    rw [sub_div, div_self (coe_ne_zero_of_not_mem hb)]
  · exact Or.inl (unit_of a ha x e)

theorem mem_localizationAt_of_isIntegral {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime)
    (hA : ∀ x : K, IsIntegral A x → x ∈ A)
    (x : K) (hx : IsIntegral (localizationAt A p) x) : x ∈ localizationAt A p := by
  letI : Algebra A (localizationAt A p) := (Subalgebra.inclusion (le_localizationAt A p)).toRingHom.toAlgebra
  haveI : IsScalarTower A (localizationAt A p) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalization p.primeCompl (localizationAt A p) := by
    refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} h => ⟨1, ?_⟩⟩⟩
    · have u := isUnitIn_localizationAt y.2
      exact IsUnit.of_mul_eq_one ⟨_, u.2.2⟩ (Subtype.ext (mul_inv_cancel₀ u.2.1))
    · obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 z.2
      refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
      show (z : K) * b = a
      rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
    · rw [show a = b from Subtype.ext (congrArg Subtype.val h :)]
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl x hx
  refine (mem_localizationAt_iff hp).2 ⟨⟨_, hA _ hm⟩, m, m.2, ?_⟩
  show x = ((m : A) : K) * x / _
  rw [mul_div_cancel_left₀ _ (coe_ne_zero_of_not_mem m.2)]

theorem mem_of_forall_mem_spec {A : Subalgebra k K} {x : K} (h : ∀ R ∈ spec A, x ∈ R) : x ∈ A := by
  let I : Ideal A :=
    { carrier := {b | (b : K) * x ∈ A}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Subalgebra.coe_add] at *
        rw [add_mul]; exact add_mem ha hb
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, ZeroMemClass.coe_zero, zero_mul]; exact zero_mem _
      smul_mem' := fun c b hb => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul] at *
        rw [mul_assoc]; exact mul_mem c.2 hb }
  by_contra hx
  have hI : I ≠ ⊤ := by
    intro e
    have : (1 : A) ∈ I := e ▸ Submodule.mem_top
    exact hx (by simpa [I] using this)
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hM.isPrime).1 (h _ ⟨M, hM.isPrime, rfl⟩)
  apply hb
  apply hIM
  show (b : K) * x ∈ A
  rw [e, mul_div_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
  exact a.2

theorem exists_isNormalAffineChart_mem_spec {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ A : Subalgebra k K, IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ W := by
  obtain ⟨⟨s, -, -, hc, e⟩, -⟩ := hW
  rw [e] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨A, hc A hA, hRA, by rw [e]; exact Set.subset_biUnion_of_mem hA⟩

theorem mem_of_isIntegral_of_isNormalVariety {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) (x : K)
    (hx : IsIntegral R x) : x ∈ R := by
  obtain ⟨A, hA, ⟨q, hq, rfl⟩, -⟩ := exists_isNormalAffineChart_mem_spec hW hR
  exact mem_localizationAt_of_isIntegral hq hA.2.2 x hx

theorem isIntegral_of_le {A R : Subalgebra k K} (h : A ≤ R) {x : K} (hx : IsIntegral A x) :
    IsIntegral R x := by
  letI : Algebra A R := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A R K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hx.tower_top

theorem isNormalAffineChart_of_spec_subset {W : PointSpace k K} (hW : IsNormalVariety W) {B : Subalgebra k K} (hfg : B.FG)
    (hB : spec B ⊆ W) :
    IsNormalAffineChart B := by
  refine ⟨hfg, fun x => ?_, fun x hx => mem_of_forall_mem_spec fun R hR => ?_⟩
  · have hbot : (⊥ : Ideal B).IsPrime := Ideal.isPrime_bot
    obtain ⟨A, hA, ⟨q, hq, e⟩, -⟩ := exists_isNormalAffineChart_mem_spec hW (hB ⟨⊥, hbot, rfl⟩)
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
    have ha' : a ∈ localizationAt B ⊥ := by rw [e]; exact le_localizationAt A q ha
    have hb' : b ∈ localizationAt B ⊥ := by rw [e]; exact le_localizationAt A q hb
    obtain ⟨a1, a2, ha2, rfl⟩ := (mem_localizationAt_iff hbot).1 ha'
    obtain ⟨b1, b2, hb2, rfl⟩ := (mem_localizationAt_iff hbot).1 hb'
    have hb1 : (b1 : K) ≠ 0 := fun h0 => hb0 (by rw [h0, zero_div])
    refine ⟨_, (a1 * b2).2, _, (a2 * b1).2, ?_, ?_⟩
    · show (a2 : K) * b1 ≠ 0
      exact mul_ne_zero (coe_ne_zero_of_not_mem ha2) hb1
    · show (a1 : K) / a2 / (b1 / b2) = (a1 : K) * b2 / (a2 * b1)
      field_simp
  · obtain ⟨p, hp, rfl⟩ := hR
    exact mem_of_isIntegral_of_isNormalVariety hW (hB ⟨p, hp, rfl⟩) x (isIntegral_of_le (le_localizationAt B p) hx)

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
