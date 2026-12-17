import Foliation.AllRanks.Global.FieldCriterion.TowerClaimStep

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def LocalEquationAssociatedToPower : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V Yq : Model k K) (Laq : DivisorList k K)
    (CS : Stages.ChartSystem k E K), IsFrameList ff Yq Laq → Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V Yq CS →
    IsKummerChartsOf K F X π ff Yq Laq CS →
    ∀ S : Stages.ResolutionSequence k E K, IsResolutionOutput K F X π Yq CS S → ∀ i < S.length,
    ∀ y' : Subalgebra k K, IsClosedPointIn (S.coarseSpace (i + 1)) y' →
    ∀ hh : Fin (extendedListUpTo Yq Laq S (i + 1)).length → K, IsLocalEquationsAt (extendedListUpTo Yq Laq S (i + 1)) y' hh →
    ∀ (B₁ : Subalgebra k E) (Q₁ : Ideal B₁), Q₁.IsPrime → Stages.IsNormalDomE B₁ → Stages.LiesOverPoint K B₁ Q₁ y' →
    ∀ (Bi : Subalgebra k E) (ph : E), Stages.IsEtaleChart K (S.charts i) Bi → Stages.IsSystemChart K (S.charts i) Bi → Bi ≤ B₁ →
      ph ∈ S.center i Bi → ph ≠ 0 → (∀ f ∈ S.center i Bi, f / ph ∈ B₁) →
      ph ^ S.integralClosureExponent i / ((hh (Fin.natAdd (Laq.pullback Yq).length (Fin.last i) : Fin (extendedListUpTo Yq Laq S (i + 1)).length) : K) : E)
          ∈ Stages.locE B₁ Q₁ ∧
        ((hh (Fin.natAdd (Laq.pullback Yq).length (Fin.last i) : Fin (extendedListUpTo Yq Laq S (i + 1)).length) : K) : E) / ph ^ S.integralClosureExponent i
          ∈ Stages.locE B₁ Q₁

def UnitRootInRefinedEtaleNbhd : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E → Algebra.IsAlgebraic K E →
  ∀ (Y : Model k K), (∃ W, IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Y W) → ∀ y' : Subalgebra k K, IsClosedPointIn Y y' →
  ∀ (B₁ : Subalgebra k E) (Q₁ : Ideal B₁), Q₁.IsPrime → Stages.IsNormalDomE B₁ → Stages.LiesOverPoint K B₁ Q₁ y' →
    (∃ M : Ideal (Stages.integralClosureIn K y' (IntermediateField.adjoin k (B₁ : Set E))), M.IsMaximal ∧
        Stages.locE B₁ Q₁ = Stages.locE (Stages.integralClosureIn K y' (IntermediateField.adjoin k (B₁ : Set E))) M) →
  ∀ (N : InvariantIdeals.EtaleNeighborhood K Y) (B₃ : Subalgebra k E) (Q₃ : Ideal B₃), IsCompatibleEtNbhd y' B₁ Q₁ N B₃ Q₃ →
  ∀ (L : IntermediateField k E) (u w : E) (n : ℕ), u ∈ InvariantIdeals.fractionFieldIn N.etaleRing ⊔ L → u ∈ Stages.locE B₁ Q₁ →
    u⁻¹ ∈ Stages.locE B₁ Q₁ → 0 < n → w ^ n = u →
    ∃ (N' : InvariantIdeals.EtaleNeighborhood K Y) (B₄ : Subalgebra k E) (Q₄ : Ideal B₄), IsCompatibleEtNbhd y' B₁ Q₁ N' B₄ Q₄ ∧
      InvariantIdeals.fractionFieldIn N.etaleRing ≤ InvariantIdeals.fractionFieldIn N'.etaleRing ∧ w ∈ InvariantIdeals.fractionFieldIn N'.etaleRing ⊔ L

theorem newRootInCompatibleField_of_localEquation_of_rootOfUnit (h1 : LocalEquationAssociatedToPower K F X π) (h2 : UnitRootInRefinedEtaleNbhd K X π) : NewRootInCompatibleField K F X π := by
  intro hS ff V Yq Laq CS hL hCP hKC S hR i hi y' hy' hh hhh B₁ Q₁ hQ₁ hB₁n hlo₁ hzB₁ Bi ph s hBi hSy hBiB₁ hph
    hph0 hs hsB₁ hdiv N B₃ Q₃ hc hfrBi
  have hk : IsAlgClosed k := hS.1
  have h0 : CharZero k := hS.2.1
  have hE : IsAlgClosed E := hS.2.2.1
  have halg : Algebra.IsAlgebraic K E := hS.2.2.2.1
  obtain ⟨hu1, hu2⟩ := h1 hS ff V Yq Laq CS hL hCP hKC S hR i hi y' hy' hh hhh B₁ Q₁ hQ₁ hB₁n hlo₁ Bi ph hBi hSy
    hBiB₁ hph hph0 hdiv
  set a : Fin (extendedListUpTo Yq Laq S (i + 1)).length := Fin.natAdd (Laq.pullback Yq).length (Fin.last i) with ha
  set x : E := ((hh a : K) : E) with hx
  have hx0 : x ≠ 0 := (map_ne_zero K.val).2 (hhh a).1
  have hea : (extendedListUpTo Yq Laq S (i + 1)).order a = S.rootOrder i * S.integralClosureExponent i :=
    Fin.append_right (Laq.pullback Yq).order (exceptionalListUpTo S (i + 1)).order (Fin.last i)
  have hRp := hR.2.2.2.2.1
  have hn : 0 < S.rootOrder i * S.integralClosureExponent i := Nat.mul_pos (hR.2.2.1 i hi).1 (hRp.2 i hi).2.2.2.1
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq x hn
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.pos_iff_ne_zero.1 hn)] at hr
    exact hx0 hr.symm
  set Lk := frameKummerField ff (extendedListUpTo Yq Laq S (i + 1)) hh with hLk
  have hrL : r ∈ Lk := by
    show r ∈ KummerCharts.kummerExtension K (toEFamily ff.equations) ff.rootDegree (toEFamily hh) (extendedListUpTo Yq Laq S (i + 1)).order
    refine IntermediateField.subset_adjoin K _ (Or.inr ⟨a, ?_⟩)
    rw [hea]; exact hr
  have hxL : x ∈ Lk := by
    show x ∈ KummerCharts.kummerExtension K (toEFamily ff.equations) ff.rootDegree (toEFamily hh) (extendedListUpTo Yq Laq S (i + 1)).order
    exact (KummerCharts.kummerExtension K (toEFamily ff.equations) ff.rootDegree (toEFamily hh) (extendedListUpTo Yq Laq S (i + 1)).order).algebraMap_mem (hh a)
  have hIdl := (hRp.2 i hi).1
  obtain ⟨⟨I, hI⟩, -⟩ := hIdl.1 Bi hBi hSy
  have hphB : ph ∈ Bi := by
    rw [hI] at hph; obtain ⟨t, -, rfl⟩ := hph; exact t.2
  have hphM : ph ∈ InvariantIdeals.fractionFieldIn N.etaleRing ⊔ Lk := hfrBi (IntermediateField.subset_adjoin k _ hphB)
  have hxM : x ∈ InvariantIdeals.fractionFieldIn N.etaleRing ⊔ Lk := le_sup_right (a := InvariantIdeals.fractionFieldIn N.etaleRing) hxL
  have huM : ph ^ S.integralClosureExponent i / x ∈ InvariantIdeals.fractionFieldIn N.etaleRing ⊔ Lk :=
    (InvariantIdeals.fractionFieldIn N.etaleRing ⊔ Lk).div_mem (pow_mem hphM (S.integralClosureExponent i)) hxM
  have huinv : (ph ^ S.integralClosureExponent i / x)⁻¹ ∈ Stages.locE B₁ Q₁ := by rw [inv_div]; exact hu2
  have hw : (s / r) ^ (S.rootOrder i * S.integralClosureExponent i) = ph ^ S.integralClosureExponent i / x := by rw [div_pow, hr, pow_mul, hs]
  obtain ⟨N', B₄, Q₄, hc', hNN', hwN'⟩ := h2 hk h0 hE halg (S.coarseSpace (i + 1)) (hRp.1 (i + 1) (by omega)).1 y' hy'
    B₁ Q₁ hQ₁ hB₁n hlo₁ hzB₁ N B₃ Q₃ hc Lk (ph ^ S.integralClosureExponent i / x) (s / r) _ huM hu1 huinv hn hw
  refine ⟨N', B₄, Q₄, hc', hNN', ?_⟩
  have hsr : s = (s / r) * r := by field_simp
  rw [hsr]
  exact (InvariantIdeals.fractionFieldIn N'.etaleRing ⊔ Lk).mul_mem hwN' (le_sup_right (a := InvariantIdeals.fractionFieldIn N'.etaleRing) hrL)

end Foliation.AllRanks.Global.FieldCriterion
