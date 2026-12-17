import Foliation.AllRanks.Global.FieldCriterion.TowerClaimFromLocalFields

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem fin_append_castSucc {α : Type*} {m n : ℕ} (u : Fin m → α) (v : Fin (n + 1) → α) (a : Fin (m + n)) :
    Fin.append u v (Fin.castSucc a : Fin (m + (n + 1))) = Fin.append u (fun j : Fin n => v (Fin.castSucc j)) a := by
  refine Fin.addCases (fun b => ?_) (fun j => ?_) a
  · have h : (Fin.castSucc (Fin.castAdd n b) : Fin (m + (n + 1))) = Fin.castAdd (n + 1) b := Fin.ext rfl
    rw [h, Fin.append_left, Fin.append_left]
  · have h : (Fin.castSucc (Fin.natAdd m j) : Fin (m + (n + 1))) = Fin.natAdd m (Fin.castSucc j) := Fin.ext rfl
    rw [h, Fin.append_right, Fin.append_right]

theorem extendedListUpTo_exponent_castSucc {K : IntermediateField k E} (Yq : Model k K) (Laq : DivisorList k K)
    (S : Stages.ResolutionSequence k E K) (i : ℕ) (a : Fin (extendedListUpTo Yq Laq S i).length) :
    (extendedListUpTo Yq Laq S (i + 1)).order (Fin.castSucc a : Fin (extendedListUpTo Yq Laq S (i + 1)).length) = (extendedListUpTo Yq Laq S i).order a :=
  fin_append_castSucc (Laq.pullback Yq).order (exceptionalListUpTo S (i + 1)).order a

theorem fin_append_pos {m n : ℕ} (u : Fin m → ℕ) (v : Fin n → ℕ) (hu : ∀ a, 0 < u a) (hv : ∀ j, 0 < v j) :
    ∀ a, 0 < Fin.append u v a := by
  intro a
  refine Fin.addCases (fun b => ?_) (fun j => ?_) a
  · rw [Fin.append_left]; exact hu b
  · rw [Fin.append_right]; exact hv j

theorem extendedListUpTo_exponent_pos {K : IntermediateField k E} (Yq : Model k K) (Laq : DivisorList k K) (S : Stages.ResolutionSequence k E K)
    (i : ℕ) (h1 : ∀ a, 1 ≤ Laq.order a) (h2 : ∀ j < i, 0 < S.rootOrder j ∧ 0 < S.integralClosureExponent j) :
    ∀ a, 0 < (extendedListUpTo Yq Laq S i).order a :=
  fin_append_pos (Laq.pullback Yq).order (exceptionalListUpTo S i).order (fun b => h1 b)
    (fun j => Nat.mul_pos (h2 j.val j.2).1 (h2 j.val j.2).2)

theorem frameKummerField_autImage_mem {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K}
    {π : IdealSheaf k K} (ff : FrameData K F X π) (La : DivisorList k K) (h : Fin La.length → K) (σ : E ≃ₐ[K] E) {x : E}
    (hx : x ∈ frameKummerField ff La h) : σ x ∈ frameKummerField ff La h := by
  have hxF' : x ∈ KummerCharts.kummerExtension K (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order := hx
  show σ x ∈ KummerCharts.kummerExtension K (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order
  have hle : (KummerCharts.kummerExtension K (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order).map σ.toAlgHom ≤
      KummerCharts.kummerExtension K (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order := by
    unfold KummerCharts.kummerExtension
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with ⟨i, hi⟩ | ⟨a, ha⟩
    · refine IntermediateField.subset_adjoin K _ (Or.inl ⟨i, ?_⟩)
      show (σ z) ^ ff.rootDegree = ((ff.equations i : K) : E)
      rw [← map_pow]
      have : z ^ ff.rootDegree = ((ff.equations i : K) : E) := hi
      rw [this]; exact σ.commutes (ff.equations i)
    · refine IntermediateField.subset_adjoin K _ (Or.inr ⟨a, ?_⟩)
      show (σ z) ^ La.order a = ((h a : K) : E)
      rw [← map_pow]
      have : z ^ La.order a = ((h a : K) : E) := ha
      rw [this]; exact σ.commutes (h a)
  exact hle ⟨x, hxF', rfl⟩

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def RootChartOverPreviousStage : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V Yq : Model k K) (Laq : DivisorList k K)
    (CS : Stages.ChartSystem k E K), IsFrameList ff Yq Laq → Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V Yq CS →
    IsKummerChartsOf K F X π ff Yq Laq CS →
    ∀ S : Stages.ResolutionSequence k E K, IsResolutionOutput K F X π Yq CS S → ∀ i < S.length,
    ∀ y' : Subalgebra k K, IsClosedPointIn (S.coarseSpace (i + 1)) y' →
    ∀ B : Subalgebra k E, Stages.IsEtaleChart K (S.charts (i + 1)) B → ∀ Q : Ideal B, Q.IsPrime →
      Stages.LiesOverPoint K B Q y' →
    ∃ (B₁ : Subalgebra k E) (Q₁ : Ideal B₁), Q₁.IsPrime ∧ B ≤ B₁ ∧ Stages.IsNormalDomE B₁ ∧
      Stages.idealSet Q₁ ∩ (B : Set E) = Stages.idealSet Q ∧ Stages.IsEtaleOverAt B B₁ (Stages.idealSet Q₁) ∧
    ∃ (Bi : Subalgebra k E) (P : Ideal Bi) (y : Subalgebra k K) (ph s : E),
      Stages.IsEtaleChart K (S.charts i) Bi ∧ Stages.IsSystemChart K (S.charts i) Bi ∧ P.IsPrime ∧ Bi ≤ B₁ ∧ Stages.idealSet Q₁ ∩ (Bi : Set E) = Stages.idealSet P ∧
      IsClosedPointIn (S.coarseSpace i) y ∧ Stages.LiesOverPoint K Bi P y ∧ Dominates y' y ∧
      (∃ M : Ideal (Stages.integralClosureIn K y (IntermediateField.adjoin k (Bi : Set E))), M.IsMaximal ∧
        Stages.locE Bi P = Stages.locE (Stages.integralClosureIn K y (IntermediateField.adjoin k (Bi : Set E))) M) ∧ (∃ M : Ideal (Stages.integralClosureIn K y' (IntermediateField.adjoin k (B₁ : Set E))), M.IsMaximal ∧
        Stages.locE B₁ Q₁ = Stages.locE (Stages.integralClosureIn K y' (IntermediateField.adjoin k (B₁ : Set E))) M) ∧
      ph ∈ S.center i Bi ∧ ph ≠ 0 ∧ s ^ S.rootOrder i = ph ∧ s ∈ B₁ ∧ (∀ f ∈ S.center i Bi, f / ph ∈ B₁) ∧
    ∃ (A₀ : Subalgebra k K) (C : Subalgebra k E), IsAffineChart A₀ ∧ spec A₀ ⊆ S.coarseSpace (i + 1) ∧ y' ∈ spec A₀ ∧
      Statement.mapToExtension K A₀ ≤ C ∧ (∀ c ∈ C, IsIntegral (Statement.mapToExtension K A₀) c) ∧ C ≤ B₁ ∧ Stages.IsEtaleOverAt C B₁ (Stages.idealSet Q₁) ∧
      (∀ b : K, b ∈ A₀ → ((b : E) ∈ Stages.idealSet Q₁ ↔ b ∈ nonUnits y')) ∧
      InvariantIdeals.fractionFieldIn C ≤ IntermediateField.adjoin k ((Bi : Set E) ∪ {s})

def CompatibleNbhdTransport : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E → Algebra.IsAlgebraic K E → IsNormalVariety X →
  ∀ (Y Y' : Model k K) (cI : IdealSheaf k K), (∃ W, IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Y W) → IsCoherentIdeal Y cI → Y' = normalizedBlowup Y cI →
  ∀ y y' : Subalgebra k K, IsClosedPointIn Y y → IsClosedPointIn Y' y' → Dominates y' y →
  ∀ (Bi : Subalgebra k E) (P : Ideal Bi), Stages.IsNormalDomE Bi → P.IsPrime →
    (∀ a : K, (a : E) ∈ Stages.fracE Bi) → Stages.LiesOverPoint K Bi P y →
    (∃ M : Ideal (Stages.integralClosureIn K y (IntermediateField.adjoin k (Bi : Set E))), M.IsMaximal ∧
        Stages.locE Bi P = Stages.locE (Stages.integralClosureIn K y (IntermediateField.adjoin k (Bi : Set E))) M) →
  ∀ (N : InvariantIdeals.EtaleNeighborhood K Y) (B'' : Subalgebra k E) (Q'' : Ideal B''), N.LiesOver y → Q''.IsPrime → Bi ≤ B'' →
    N.etaleRing ≤ B'' → Stages.idealSet Q'' ∩ (Bi : Set E) = Stages.idealSet P → Stages.IsEtaleOverAt Bi B'' (Stages.idealSet Q'') →
    (∀ b : K, b ∈ N.piece → ((b : E) ∈ Stages.idealSet Q'' ↔ b ∈ nonUnits y)) →
  ∀ (B₁ : Subalgebra k E) (Q₁ : Ideal B₁), Q₁.IsPrime → Bi ≤ B₁ → Stages.idealSet Q₁ ∩ (Bi : Set E) = Stages.idealSet P →
    Stages.LiesOverPoint K B₁ Q₁ y' →
  ∀ (N₀ : InvariantIdeals.EtaleNeighborhood K Y') (B₀ : Subalgebra k E) (Q₀ : Ideal B₀), IsCompatibleEtNbhd y' B₁ Q₁ N₀ B₀ Q₀ →
    ∃ τ : E ≃ₐ[K] E, (∀ z ∈ InvariantIdeals.fractionFieldIn Bi, τ z = z) ∧
    ∃ (N' : InvariantIdeals.EtaleNeighborhood K Y') (B₃ : Subalgebra k E) (Q₃ : Ideal B₃), IsCompatibleEtNbhd y' B₁ Q₁ N' B₃ Q₃ ∧
      InvariantIdeals.fractionFieldIn N₀.etaleRing ≤ InvariantIdeals.fractionFieldIn N'.etaleRing ∧ ∀ z ∈ InvariantIdeals.fractionFieldIn N.etaleRing, τ z ∈ InvariantIdeals.fractionFieldIn N'.etaleRing

def NewRootInCompatibleField : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V Yq : Model k K) (Laq : DivisorList k K)
    (CS : Stages.ChartSystem k E K), IsFrameList ff Yq Laq → Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V Yq CS →
    IsKummerChartsOf K F X π ff Yq Laq CS →
    ∀ S : Stages.ResolutionSequence k E K, IsResolutionOutput K F X π Yq CS S → ∀ i < S.length,
    ∀ y' : Subalgebra k K, IsClosedPointIn (S.coarseSpace (i + 1)) y' →
    ∀ hh : Fin (extendedListUpTo Yq Laq S (i + 1)).length → K, IsLocalEquationsAt (extendedListUpTo Yq Laq S (i + 1)) y' hh →
    ∀ (B₁ : Subalgebra k E) (Q₁ : Ideal B₁), Q₁.IsPrime → Stages.IsNormalDomE B₁ → Stages.LiesOverPoint K B₁ Q₁ y' →
    (∃ M : Ideal (Stages.integralClosureIn K y' (IntermediateField.adjoin k (B₁ : Set E))), M.IsMaximal ∧
        Stages.locE B₁ Q₁ = Stages.locE (Stages.integralClosureIn K y' (IntermediateField.adjoin k (B₁ : Set E))) M) →
    ∀ (Bi : Subalgebra k E) (ph s : E), Stages.IsEtaleChart K (S.charts i) Bi → Stages.IsSystemChart K (S.charts i) Bi → Bi ≤ B₁ → ph ∈ S.center i Bi → ph ≠ 0 →
      s ^ S.rootOrder i = ph → s ∈ B₁ → (∀ f ∈ S.center i Bi, f / ph ∈ B₁) →
    ∀ (N : InvariantIdeals.EtaleNeighborhood K (S.coarseSpace (i + 1))) (B₃ : Subalgebra k E) (Q₃ : Ideal B₃), IsCompatibleEtNbhd y' B₁ Q₁ N B₃ Q₃ →
      InvariantIdeals.fractionFieldIn Bi ≤ InvariantIdeals.fractionFieldIn N.etaleRing ⊔ frameKummerField ff (extendedListUpTo Yq Laq S (i + 1)) hh →
    ∃ (N' : InvariantIdeals.EtaleNeighborhood K (S.coarseSpace (i + 1))) (B₄ : Subalgebra k E) (Q₄ : Ideal B₄), IsCompatibleEtNbhd y' B₁ Q₁ N' B₄ Q₄ ∧
      InvariantIdeals.fractionFieldIn N.etaleRing ≤ InvariantIdeals.fractionFieldIn N'.etaleRing ∧ s ∈ InvariantIdeals.fractionFieldIn N'.etaleRing ⊔ frameKummerField ff (extendedListUpTo Yq Laq S (i + 1)) hh

def LocalEquationsDescend : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V Yq : Model k K) (Laq : DivisorList k K)
    (CS : Stages.ChartSystem k E K), IsFrameList ff Yq Laq → Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V Yq CS →
    IsKummerChartsOf K F X π ff Yq Laq CS →
    ∀ S : Stages.ResolutionSequence k E K, IsResolutionOutput K F X π Yq CS S → ∀ i < S.length,
    ∀ y : Subalgebra k K, IsClosedPointIn (S.coarseSpace i) y → ∀ y' : Subalgebra k K, IsClosedPointIn (S.coarseSpace (i + 1)) y' →
      Dominates y' y →
    ∀ hh' : Fin (extendedListUpTo Yq Laq S (i + 1)).length → K, IsLocalEquationsAt (extendedListUpTo Yq Laq S (i + 1)) y' hh' →
    ∃ hh : Fin (extendedListUpTo Yq Laq S i).length → K, IsLocalEquationsAt (extendedListUpTo Yq Laq S i) y hh ∧
      ∀ a, spanIn y' {hh a} = spanIn y' {hh' (Fin.castSucc a : Fin (extendedListUpTo Yq Laq S (i + 1)).length)}

theorem chartFieldInKummerFieldStep_of_inputs (hLF : LocalFieldComparisonAtClosedPoint K X π) (hAdj : UnitRootsInCompatibleNbhd K X π) (h1 : RootChartOverPreviousStage K F X π)
    (h3 : CompatibleNbhdTransport K X π) (h4 : NewRootInCompatibleField K F X π) (h5 : LocalEquationsDescend K F X π) :
    ChartFieldInKummerFieldStep K F X π := by
  intro hS ff V Yq Laq CS hL hCP hKC S hR i hi hCi
  have hk : IsAlgClosed k := hS.1
  have h0 : CharZero k := hS.2.1
  have hE : IsAlgClosed E := hS.2.2.1
  have halg : Algebra.IsAlgebraic K E := hS.2.2.2.1
  have hLoc := compatibleLocalFieldComparison_of K X π hLF
  intro y' hy' B hB Q hQ hlo hh' hhh'
  obtain ⟨B₁, Q₁, hQ₁, hBB₁, hB₁n, htr, hEt, Bi, P, y, ph, s, hBi, hSy, hP, hBiB₁, htrP, hy, hloP, hdom, hzBi, hzB₁, hph, hph0,
    hs, hsB₁, hdiv, A₀, C, hA₀, hA₀Y, hy'A₀, hAC, hCint, hCB₁, hEtC, htrA, hfrC⟩ :=
    h1 hS ff V Yq Laq CS hL hCP hKC S hR i hi y' hy' B hB Q hQ hlo
  have hRp := hR.2.2.2.2.1
  have hY1 : ∃ W, IsNormalizedBlowupModel X π W ∧ IsOpenSubspace (S.coarseSpace (i + 1)) W := (hRp.1 (i + 1) (by omega)).1
  have hYi : ∃ W, IsNormalizedBlowupModel X π W ∧ IsOpenSubspace (S.coarseSpace i) W := (hRp.1 i (by omega)).1
  obtain ⟨-, hcs, hnbl, -⟩ := hRp.2 i hi
  obtain ⟨N₄, B₃, Q₃, hc4, hfr4⟩ := hLoc hk h0 hE halg hCP.2.1 (S.coarseSpace (i + 1)) hY1 y' hy' A₀ hA₀ hA₀Y hy'A₀
    C B₁ Q₁ hQ₁ hAC hCint hCB₁ hB₁n hEtC htrA
  obtain ⟨hhi, hhhi, hspan⟩ := h5 hS ff V Yq Laq CS hL hCP hKC S hR i hi y hy y' hy' hdom hh' hhh'
  obtain ⟨Ni, hNiy, B'', Q'', hQ'', hBiB'', hNiB'', htr'', hEt'', htrN'', hfri⟩ :=
    hCi y hy Bi hBi P hP hloP hhi hhhi
  have hlo₁ : Stages.LiesOverPoint K B₁ Q₁ y' := liesOver_of_le_of_inter_eq K hBB₁ hQ₁ htr hlo
  obtain ⟨τ, hτ, N', B₅, Q₅, hc', hN4N', hτN⟩ := h3 hk h0 hE halg hCP.2.1 (S.coarseSpace i) (S.coarseSpace (i + 1)) (S.coarseIdeal i) hYi
    hcs hnbl y y' hy hy' hdom Bi P hBi.1 hP hBi.2.1 hloP hzBi Ni B'' Q'' hNiy hQ'' hBiB'' hNiB'' htr'' hEt'' htrN''
    B₁ Q₁ hQ₁ hBiB₁ htrP hlo₁ N₄ B₃ Q₃ hc4

  have hfrBi : InvariantIdeals.fractionFieldIn Bi ≤ InvariantIdeals.fractionFieldIn N'.etaleRing ⊔ frameKummerField ff (extendedListUpTo Yq Laq S i) hhi := by
    intro z hz
    let M := InvariantIdeals.fractionFieldIn N'.etaleRing ⊔ frameKummerField ff (extendedListUpTo Yq Laq S i) hhi
    have hT : InvariantIdeals.fractionFieldIn Ni.etaleRing ⊔ frameKummerField ff (extendedListUpTo Yq Laq S i) hhi ≤
        M.map (τ.symm.toAlgHom.restrictScalars k) := by
      refine sup_le (fun x hx => ⟨τ x, le_sup_left (a := InvariantIdeals.fractionFieldIn N'.etaleRing)
          (b := frameKummerField ff (extendedListUpTo Yq Laq S i) hhi) (hτN x hx), ?_⟩)
        (fun x hx => ⟨τ x, le_sup_right (a := InvariantIdeals.fractionFieldIn N'.etaleRing)
          (b := frameKummerField ff (extendedListUpTo Yq Laq S i) hhi) (frameKummerField_autImage_mem ff _ hhi τ hx), ?_⟩)
      · show τ.symm (τ x) = x; exact τ.symm_apply_apply x
      · show τ.symm (τ x) = x; exact τ.symm_apply_apply x
    obtain ⟨m, hm, hmz⟩ := hT (hfri hz)
    have e1 : τ z = m := by
      rw [← hmz]; show τ (τ.symm m) = m; exact τ.apply_symm_apply m
    have e2 : τ z = z := hτ z hz
    rw [← e2, e1]; exact hm

  have hpos : ∀ a, 0 < (extendedListUpTo Yq Laq S i).order a :=
    extendedListUpTo_exponent_pos Yq Laq S i (fun a => (hL.2 a).2.2) (fun j hj =>
      ⟨(hR.2.2.1 j (by omega)).1, (hRp.2 j (by omega)).2.2.2.1⟩)
  let u : Fin (extendedListUpTo Yq Laq S i).length → K := fun a =>
    hh' (Fin.castSucc a : Fin (extendedListUpTo Yq Laq S (i + 1)).length) / hhi a
  have hu : ∀ a, IsUnitIn y' (u a) := fun a =>
    isUnitIn_quotient_of_spanIn_eq' (hhhi a).1 (hhh' _).1 (hspan a)
  let w : Fin (extendedListUpTo Yq Laq S i).length → E := fun a =>
    Classical.choose (IsAlgClosed.exists_pow_nat_eq ((u a : K) : E) (hpos a))
  have hw : ∀ a, w a ^ (extendedListUpTo Yq Laq S i).order a = ((u a : K) : E) := fun a =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq ((u a : K) : E) (hpos a))
  obtain ⟨N₂, B₆, Q₆, hc2, hN'N₂, hwN₂⟩ := hAdj hk h0 hE halg (S.coarseSpace (i + 1)) hY1 y' hy' B₁ Q₁ N' B₅ Q₅ hc'
    _ u (fun a => (extendedListUpTo Yq Laq S i).order a) w hu hpos hw
  have hKF : frameKummerField ff (extendedListUpTo Yq Laq S i) hhi ≤
      InvariantIdeals.fractionFieldIn N₂.etaleRing ⊔ frameKummerField ff (extendedListUpTo Yq Laq S (i + 1)) hh' := by
    refine frameKummerField_le_sup ff hhi hh' (fun a => (Fin.castSucc a : Fin (extendedListUpTo Yq Laq S (i + 1)).length))
      (fun a => extendedListUpTo_exponent_castSucc Yq Laq S i a) (InvariantIdeals.fractionFieldIn N₂.etaleRing) w hwN₂ ?_ ?_
    · intro a h0'
      have := hw a
      rw [h0', zero_pow (Nat.pos_iff_ne_zero.1 (hpos a))] at this
      exact (hu a).2.1 ((map_eq_zero K.val).1 this.symm)
    · intro a
      rw [hw a]
      have hh0 : ((hhi a : K) : E) ≠ 0 := (map_ne_zero K.val).2 (hhhi a).1
      show ((hh' (Fin.castSucc a : Fin (extendedListUpTo Yq Laq S (i + 1)).length) / hhi a : K) : E) * ((hhi a : K) : E) =
        ((hh' (Fin.castSucc a : Fin (extendedListUpTo Yq Laq S (i + 1)).length) : K) : E)
      rw [show ((hh' (Fin.castSucc a : Fin (extendedListUpTo Yq Laq S (i + 1)).length) / hhi a : K) : E) =
        ((hh' (Fin.castSucc a : Fin (extendedListUpTo Yq Laq S (i + 1)).length) : K) : E) / ((hhi a : K) : E) from
        map_div₀ K.val _ _]
      field_simp
  have hfrBi2 : InvariantIdeals.fractionFieldIn Bi ≤ InvariantIdeals.fractionFieldIn N₂.etaleRing ⊔ frameKummerField ff (extendedListUpTo Yq Laq S (i + 1)) hh' :=
    hfrBi.trans (sup_le ((IntermediateField.adjoin.mono k _ _ (fun x hx => hx)).trans
      (hN'N₂.trans le_sup_left)) hKF)
  obtain ⟨N₃, B₇, Q₇, hc3, hN₂N₃, hsN₃⟩ := h4 hS ff V Yq Laq CS hL hCP hKC S hR i hi y' hy' hh' hhh' B₁ Q₁ hQ₁
    hB₁n hlo₁ hzB₁ Bi ph s hBi hSy hBiB₁ hph hph0 hs hsB₁ hdiv N₂ B₆ Q₆ hc2 hfrBi2
  have hc : IsCompatibleEtNbhd y' B Q N₃ B₇ Q₇ := isCompatibleEtNbhd_of_le hBB₁ htr hEt hc3
  obtain ⟨hLO, hQp, hBle, hNle, -, htr', hEt', htrace⟩ := hc
  refine ⟨N₃, hLO, B₇, Q₇, hQp, hBle, hNle, htr', hEt', htrace, ?_⟩
  have hM : InvariantIdeals.fractionFieldIn N₂.etaleRing ⊔ frameKummerField ff (extendedListUpTo Yq Laq S (i + 1)) hh' ≤
      InvariantIdeals.fractionFieldIn N₃.etaleRing ⊔ frameKummerField ff (extendedListUpTo Yq Laq S (i + 1)) hh' := sup_le_sup_right hN₂N₃ _
  have hCM : InvariantIdeals.fractionFieldIn C ≤ InvariantIdeals.fractionFieldIn N₃.etaleRing ⊔ frameKummerField ff (extendedListUpTo Yq Laq S (i + 1)) hh' := by
    refine hfrC.trans ?_
    rw [IntermediateField.adjoin_le_iff]
    rintro x (hx | hx)
    · exact hM (hfrBi2 (IntermediateField.subset_adjoin k _ hx))
    · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hsN₃
  calc InvariantIdeals.fractionFieldIn B ≤ InvariantIdeals.fractionFieldIn B₁ := IntermediateField.adjoin.mono k _ _ hBB₁
    _ ≤ InvariantIdeals.fractionFieldIn N₄.etaleRing ⊔ InvariantIdeals.fractionFieldIn C := hfr4
    _ ≤ InvariantIdeals.fractionFieldIn N₃.etaleRing ⊔ frameKummerField ff (extendedListUpTo Yq Laq S (i + 1)) hh' :=
      sup_le ((hN4N'.trans (hN'N₂.trans hN₂N₃)).trans le_sup_left) hCM

theorem chartFieldKummerForm_of_all_stepInputs (hLF : LocalFieldComparisonAtClosedPoint K X π) (hAdj : UnitRootsInCompatibleNbhd K X π) (h1 : RootChartOverPreviousStage K F X π)
    (h3 : CompatibleNbhdTransport K X π) (h4 : NewRootInCompatibleField K F X π) (h5 : LocalEquationsDescend K F X π) : ChartFieldKummerForm K F X π :=
  chartFieldKummerForm_of_chartFieldInKummerFieldStep K X π F hLF hAdj (chartFieldInKummerFieldStep_of_inputs K F X π hLF hAdj h1 h3 h4 h5)

end Foliation.AllRanks.Global.FieldCriterion
