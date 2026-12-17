import Foliation.AllRanks.Global.FieldCriterion.TowerClaimGenericLemmas
import Foliation.Compat.Algebra.LocalizationAndDomination

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def IsCompatibleEtNbhd {K : IntermediateField k E} {Y : Model k K} (y : Subalgebra k K) (B : Subalgebra k E) (Q : Ideal B)
    (N : InvariantIdeals.EtaleNeighborhood K Y) (B'' : Subalgebra k E) (Q'' : Ideal B'') : Prop :=
  N.LiesOver y ∧ Q''.IsPrime ∧ B ≤ B'' ∧ N.etaleRing ≤ B'' ∧ Stages.IsNormalDomE B'' ∧
    Stages.idealSet Q'' ∩ (B : Set E) = Stages.idealSet Q ∧ Stages.IsEtaleOverAt B B'' (Stages.idealSet Q'') ∧
    (∀ b : K, b ∈ N.piece → ((b : E) ∈ Stages.idealSet Q'' ↔ b ∈ nonUnits y))

variable (K : IntermediateField k E)

def PointsUnderPrimeEqual : Prop :=
  ∀ (W : Model k K), IsNormalVariety W → ∀ R₁ ∈ W, ∀ R₂ ∈ W, ∀ (B : Subalgebra k E) (Q : Ideal B), Q.IsPrime →
    Stages.LiesOverPoint K B Q R₁ → Stages.LiesOverPoint K B Q R₂ → R₁ = R₂

def CompatibleLocalFieldComparison (X : Model k K) (π : IdealSheaf k K) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E → Algebra.IsAlgebraic K E → IsNormalVariety X →
  ∀ (Y : Model k K), (∃ W, IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Y W) →
  ∀ x : Subalgebra k K, IsClosedPointIn Y x → ∀ A₀ : Subalgebra k K, IsAffineChart A₀ → spec A₀ ⊆ Y → x ∈ spec A₀ →
  ∀ (C B'' : Subalgebra k E) (Q'' : Ideal B''), Q''.IsPrime → Statement.mapToExtension K A₀ ≤ C → (∀ c ∈ C, IsIntegral (Statement.mapToExtension K A₀) c) →
    C ≤ B'' → Stages.IsNormalDomE B'' → Stages.IsEtaleOverAt C B'' (Stages.idealSet Q'') →
    (∀ b : K, b ∈ A₀ → ((b : E) ∈ Stages.idealSet Q'' ↔ b ∈ nonUnits x)) →
    ∃ (N : InvariantIdeals.EtaleNeighborhood K Y) (B₃ : Subalgebra k E) (Q₃ : Ideal B₃), IsCompatibleEtNbhd x B'' Q'' N B₃ Q₃ ∧
      InvariantIdeals.fractionFieldIn B'' ≤ InvariantIdeals.fractionFieldIn N.etaleRing ⊔ InvariantIdeals.fractionFieldIn C

def UnitRootsInCompatibleNbhd (X : Model k K) (π : IdealSheaf k K) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E → Algebra.IsAlgebraic K E →
  ∀ (Y : Model k K), (∃ W, IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Y W) → ∀ y : Subalgebra k K, IsClosedPointIn Y y →
  ∀ (B : Subalgebra k E) (Q : Ideal B) (N : InvariantIdeals.EtaleNeighborhood K Y) (B'' : Subalgebra k E) (Q'' : Ideal B''),
    IsCompatibleEtNbhd y B Q N B'' Q'' →
  ∀ (t : ℕ) (u : Fin t → K) (n : Fin t → ℕ) (w : Fin t → E), (∀ a, IsUnitIn y (u a)) → (∀ a, 0 < n a) →
    (∀ a, w a ^ n a = ((u a : K) : E)) →
    ∃ (N' : InvariantIdeals.EtaleNeighborhood K Y) (B₃ : Subalgebra k E) (Q₃ : Ideal B₃), IsCompatibleEtNbhd y B Q N' B₃ Q₃ ∧
      InvariantIdeals.fractionFieldIn N.etaleRing ≤ InvariantIdeals.fractionFieldIn N'.etaleRing ∧ ∀ a, w a ∈ InvariantIdeals.fractionFieldIn N'.etaleRing

theorem autImage_frameKummerChart_eq {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K}
    {π : IdealSheaf k K} (ff : FrameData K F X π) (A : Subalgebra k K) (La : DivisorList k K) (h : Fin La.length → K)
    (σ : E ≃ₐ[K] E) : Stages.autImage K σ (frameKummerChart ff A La h) = frameKummerChart ff A La h := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact autImage_mem_frameKummerChart ff A La h σ hx
  · exact le_autImage_frameKummerChart ff A La h σ

theorem isCompatibleEtNbhd_of_le {K : IntermediateField k E} {Y : Model k K} {y : Subalgebra k K} {B B₁ : Subalgebra k E}
    {Q : Ideal B} {Q₁ : Ideal B₁} (hBB₁ : B ≤ B₁) (htr : Stages.idealSet Q₁ ∩ (B : Set E) = Stages.idealSet Q)
    (hEt : Stages.IsEtaleOverAt B B₁ (Stages.idealSet Q₁)) {N : InvariantIdeals.EtaleNeighborhood K Y} {B'' : Subalgebra k E} {Q'' : Ideal B''}
    (hc : IsCompatibleEtNbhd y B₁ Q₁ N B'' Q'') : IsCompatibleEtNbhd y B Q N B'' Q'' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
  refine ⟨h1, h2, hBB₁.trans h3, h4, h5, ?_, isEtaleOverAt_trans h2 h6 hEt h7, h8⟩
  have hsub : (B : Set E) ⊆ (B₁ : Set E) := hBB₁
  rw [← htr, ← h6, Set.inter_assoc, Set.inter_eq_right.2 hsub]

variable (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem chartFieldInKummerFieldBase_of_inputs (hSep : PointsUnderPrimeEqual K) (hLoc : CompatibleLocalFieldComparison K X π) (hAdj : UnitRootsInCompatibleNbhd K X π) :
    ChartFieldInKummerFieldBase K F X π := by
  intro hS ff V Yq Laq CS hL hCP hKC S hR
  have hk : IsAlgClosed k := hS.1
  have h0 : CharZero k := hS.2.1
  have hE : IsAlgClosed E := hS.2.2.1
  have halg : Algebra.IsAlgebraic K E := hS.2.2.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  intro y hy B hB Q hQ hlo hh hhh
  obtain ⟨hY0, hC0, -⟩ := hR
  rw [hY0] at hy ⊢
  rw [hC0] at hB
  obtain ⟨c, σ, B₁, Q₁, hQ₁, hBB₁, hσB₁, hB₁n, htr, hEt1, hEt2⟩ := hB.2.2 Q hQ
  obtain ⟨A', h', hTA, hBc⟩ := hKC c
  have hBc' : (CS.toChartFamily).chart c = frameKummerChart ff A' Laq h' := hBc
  rw [hBc', autImage_frameKummerChart_eq] at hσB₁ hEt2
  have hCB₁ : frameKummerChart ff A' Laq h' ≤ B₁ := hσB₁
  have hEtC : Stages.IsEtaleOverAt (frameKummerChart ff A' Laq h') B₁ (Stages.idealSet Q₁) := hEt2
  have hAC : Statement.mapToExtension K A' ≤ frameKummerChart ff A' Laq h' :=
    KummerCharts.le_kummerChart K (Statement.mapToExtension K A') (toEFamily ff.equations) ff.rootDegree (toEFamily h') Laq.order (by
      rintro _ ⟨b, -, rfl⟩; exact b.2)
  have hCint : ∀ c ∈ frameKummerChart ff A' Laq h', IsIntegral (Statement.mapToExtension K A') c := fun c hc => hc.1
  obtain ⟨W, hWm, hWo⟩ := hCP.2.2.2.2.1
  have hWv : IsNormalVariety W := isNormalVariety_of_isNormalizedBlowupModel' hCP.2.1 hWm
  have hlo₁ : Stages.LiesOverPoint K B₁ Q₁ y := liesOver_of_le_of_inter_eq K hBB₁ hQ₁ htr hlo
  obtain ⟨p, hp, hlp⟩ := liesOver_of_toE_le K (hAC.trans hCB₁) hQ₁
  have hyeq : y = Desingularization.LogRegularModels.localizationAt A' p :=
    hSep W hWv y (hWo.1 hy.1) (Desingularization.LogRegularModels.localizationAt A' p) (hWo.1 (hTA.2.1 ⟨p, hp, rfl⟩)) B₁ Q₁ hQ₁ hlo₁ hlp
  have hyA' : y ∈ spec A' := ⟨p, hp, hyeq⟩
  have htrA : ∀ b : K, b ∈ A' → ((b : E) ∈ Stages.idealSet Q₁ ↔ b ∈ nonUnits y) := by
    intro b hb
    refine mem_idealSet_iff_mem_nonUnits_of_liesOver K hQ₁ hlo₁ ?_ ((hAC.trans hCB₁) ⟨b, hb, rfl⟩)
    rw [hyeq]; exact InvariantIdeals.self_le_localizationAt A' p hb
  obtain ⟨N₁, B₃, Q₃, hcp1, hfr1⟩ := hLoc hk h0 hE halg hCP.2.1 Yq ⟨W, hWm, hWo⟩ y hy A' hTA.1 hTA.2.1 hyA'
    (frameKummerChart ff A' Laq h') B₁ Q₁ hQ₁ hAC hCint hCB₁ hB₁n hEtC htrA

  have hyLoc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra y := by rw [hyeq]; exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hp
  have hspan : ∀ a : Fin Laq.length, spanIn y {h' a} = spanIn y {hh (Fin.castAdd 0 a)} := by
    intro a
    have h1 := (hhh (Fin.castAdd 0 a)).2
    have hD : (extendedListUpTo Yq Laq S 0).divisor (Fin.castAdd 0 a) = pullback Yq (Laq.divisor a) :=
      Fin.append_left (Laq.pullback Yq).divisor (exceptionalListUpTo S 0).divisor a
    rw [hD, pull_eq_of_dominates hWv hWo.1 (Laq.divisor a) hyLoc hy.1 ⟨le_rfl, subset_rfl⟩,
      (hTA.2.2 a).2 y hyA'] at h1
    rw [← h1]
    unfold spanIn
    rw [Submodule.span_eq]
  let u : Fin Laq.length → K := fun a => hh (Fin.castAdd 0 a) / h' a
  have hu : ∀ a, IsUnitIn y (u a) := fun a =>
    isUnitIn_quotient_of_spanIn_eq' (hTA.2.2 a).1 (hhh (Fin.castAdd 0 a)).1 (hspan a)
  have hn : ∀ a, 0 < Laq.order a := fun a => (hL.2 a).2.2
  let w : Fin Laq.length → E := fun a => Classical.choose (IsAlgClosed.exists_pow_nat_eq ((u a : K) : E) (hn a))
  have hw : ∀ a, w a ^ Laq.order a = ((u a : K) : E) := fun a =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq ((u a : K) : E) (hn a))
  obtain ⟨N, B₄, Q₄, hcp2, hfrN, hwN⟩ := hAdj hk h0 hE halg Yq ⟨W, hWm, hWo⟩ y hy B₁ Q₁ N₁ B₃ Q₃ hcp1
    Laq.length u (fun a => Laq.order a) w hu hn hw
  have hc : IsCompatibleEtNbhd y B Q N B₄ Q₄ := isCompatibleEtNbhd_of_le hBB₁ htr hEt1 hcp2
  obtain ⟨hLO, hQp, hBle, hNle, -, htr', hEt', htrace⟩ := hc
  refine ⟨N, hLO, B₄, Q₄, hQp, hBle, hNle, htr', hEt', htrace, ?_⟩

  have hKF : frameKummerField ff Laq h' ≤ InvariantIdeals.fractionFieldIn N.etaleRing ⊔ frameKummerField ff (extendedListUpTo Yq Laq S 0) hh := by
    refine frameKummerField_le_sup ff h' hh (Fin.castAdd 0) (fun a => Fin.append_left (Laq.pullback Yq).order (exceptionalListUpTo S 0).order a) (InvariantIdeals.fractionFieldIn N.etaleRing) w hwN
      ?_ ?_
    · intro a h0'
      have := hw a
      rw [h0', zero_pow (Nat.pos_iff_ne_zero.1 (hn a))] at this
      exact (hu a).2.1 ((map_eq_zero K.val).1 this.symm)
    · intro a
      rw [hw a]
      have hh'0 : ((h' a : K) : E) ≠ 0 := (map_ne_zero K.val).2 (hTA.2.2 a).1
      show ((hh (Fin.castAdd 0 a) / h' a : K) : E) * ((h' a : K) : E) = ((hh (Fin.castAdd 0 a) : K) : E)
      rw [show ((hh (Fin.castAdd 0 a) / h' a : K) : E) = ((hh (Fin.castAdd 0 a) : K) : E) / ((h' a : K) : E) from
        map_div₀ K.val _ _]
      field_simp
  have hCF : InvariantIdeals.fractionFieldIn (frameKummerChart ff A' Laq h') ≤ frameKummerField ff Laq h' := by
    unfold InvariantIdeals.fractionFieldIn
    rw [IntermediateField.adjoin_le_iff]
    intro x hx; exact hx.2
  calc InvariantIdeals.fractionFieldIn B ≤ InvariantIdeals.fractionFieldIn B₁ := IntermediateField.adjoin.mono k _ _ hBB₁
    _ ≤ InvariantIdeals.fractionFieldIn N₁.etaleRing ⊔ InvariantIdeals.fractionFieldIn (frameKummerChart ff A' Laq h') := hfr1
    _ ≤ InvariantIdeals.fractionFieldIn N.etaleRing ⊔ frameKummerField ff (extendedListUpTo Yq Laq S 0) hh :=
      sup_le (hfrN.trans le_sup_left) (hCF.trans hKF)

end Foliation.AllRanks.Global.FieldCriterion
