import Foliation.AllRanks.Global.FieldCriterion.TowerClaimBaseCase

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Loc

variable {L : Type u} [Field L] [Algebra k L]

theorem isUnit_subring_iff_inv_mem {S : Subring L} {f : L} (hf : f ∈ S) :
    IsUnit (⟨f, hf⟩ : S) ↔ (f ≠ 0 ∧ f⁻¹ ∈ S) := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 : f * (((u⁻¹ : Sˣ) : S) : L) = 1 := by
      have h := congrArg (fun z : S => (z : L)) u.mul_inv
      have hu' : ((u : S) : L) = f := by rw [hu]
      simp only [Subring.coe_mul, Subring.coe_one, hu'] at h
      exact h
    refine ⟨?_, ?_⟩
    · intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
    · rw [← eq_inv_of_mul_eq_one_right h1]; exact (((u⁻¹ : Sˣ) : S)).2
  · rintro ⟨h0, hinv⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨f⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩

theorem isLocalRing_localizationAt_toSubring {A : Subalgebra k L} {p : Ideal A} (hp : p.IsPrime) :
    IsLocalRing (Desingularization.LogRegularModels.localizationAt A p).toSubring := by
  have key : ∀ z : (Desingularization.LogRegularModels.localizationAt A p).toSubring, ¬ IsUnit z →
      ∃ a b : A, a ∈ p ∧ b ∉ p ∧ (z : L) = a / b := by
    intro z hz
    have hN : (z : L) ∈ nonUnits (Desingularization.LogRegularModels.localizationAt A p) :=
      ⟨z.2, fun hU => hz ((isUnit_subring_iff_inv_mem z.2).2 ⟨hU.2.1, hU.2.2⟩)⟩
    exact exists_quotient_of_mem_nonUnits_localizationAt hp hN
  refine IsLocalRing.of_nonunits_add ?_
  intro z1 z2 h1 h2
  obtain ⟨a1, b1, ha1, hb1, hz1⟩ := key z1 h1
  obtain ⟨a2, b2, ha2, hb2, hz2⟩ := key z2 h2
  have hb12 : b1 * b2 ∉ p := fun h => (hp.mem_or_mem h).elim hb1 hb2
  have hz : ((z1 + z2 : (Desingularization.LogRegularModels.localizationAt A p).toSubring) : L) =
      ((a1 * b2 + b1 * a2 : A) : L) / ((b1 * b2 : A) : L) := by
    push_cast
    rw [hz1, hz2, div_add_div _ _ (InvariantIdeals.coe_ne_zero_of_not_mem hb1) (InvariantIdeals.coe_ne_zero_of_not_mem hb2)]
  have hN := quotient_mem_nonUnits_localizationAt hp (a := a1 * b2 + b1 * a2) (p.add_mem (p.mul_mem_right b2 ha1) (p.mul_mem_left b1 ha2)) hb12
  rw [← hz] at hN
  show ¬ IsUnit (z1 + z2)
  intro hU
  obtain ⟨h0, hi⟩ := (isUnit_subring_iff_inv_mem (z1 + z2).2).1 hU
  exact hN.2 ⟨(z1 + z2).2, h0, hi⟩

end Loc

variable (K : IntermediateField k E)

theorem mem_nonUnits_toE {R : Subalgebra k K} {x : K} (hx : x ∈ nonUnits R) : ((x : K) : E) ∈ nonUnits (Statement.mapToExtension K R) := by
  refine ⟨⟨x, hx.1, rfl⟩, fun hU => hx.2 ⟨hx.1, fun h0 => hU.2.1 (by rw [h0]; rfl), ?_⟩⟩
  obtain ⟨z, hz, hzeq⟩ := hU.2.2
  have hz' : z = x⁻¹ := by
    apply (K.val : K →+* E).injective
    exact hzeq.trans (map_inv₀ K.val x).symm
  rw [← hz']; exact hz

theorem pointsUnderPrimeEqual : PointsUnderPrimeEqual K := by
  intro W hW R₁ h1 R₂ h2 B Q hQ hl1 hl2
  haveI : IsLocalRing (Desingularization.LogRegularModels.localizationAt B Q).toSubring := isLocalRing_localizationAt_toSubring hQ
  obtain ⟨V, hVle⟩ := LocalSubring.exists_le_valuationSubring
    (LocalSubring.mk (Desingularization.LogRegularModels.localizationAt B Q).toSubring)
  obtain ⟨hsub, hloc⟩ := (LocalSubring.le_def).1 hVle
  have hmem : ∀ x : E, x ∈ Desingularization.LogRegularModels.localizationAt B Q → x ∈ V := fun x hx => hsub hx
  let V' : Subalgebra k E :=
    { V.toSubring with algebraMap_mem' := fun c => hmem _ ((Desingularization.LogRegularModels.localizationAt B Q).algebraMap_mem c) }
  let O : Subalgebra k K := V'.comap K.val
  have hO : ∀ x : K, x ∈ O ↔ ((x : K) : E) ∈ V := fun x => Iff.rfl
  have hval : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O := by
    intro x
    rcases V.mem_or_inv_mem ((x : K) : E) with h | h
    · exact Or.inl h
    · right
      rw [hO, show (((x⁻¹ : K)) : E) = ((x : K) : E)⁻¹ from map_inv₀ K.val x]
      exact h
  have hdom : ∀ R : Subalgebra k K, Stages.LiesOverPoint K B Q R → Dominates O R := by
    intro R hl
    refine ⟨fun x hx => hmem _ (hl.1 ⟨x, hx, rfl⟩), ?_⟩
    intro x hxN
    have hE : ((x : K) : E) ∈ nonUnits (Desingularization.LogRegularModels.localizationAt B Q) := hl.2 (mem_nonUnits_toE K hxN)
    refine ⟨hmem _ hE.1, ?_⟩
    rintro ⟨-, hx0, hxinv⟩
    apply hE.2
    have hxV : ((x : K) : E) ∈ V.toLocalSubring.toSubring := hmem _ hE.1
    have hU : IsUnit (⟨((x : K) : E), hxV⟩ : V.toLocalSubring.toSubring) := by
      refine (isUnit_subring_iff_inv_mem hxV).2 ⟨(map_ne_zero K.val).2 hx0, ?_⟩
      have : ((x⁻¹ : K) : E) ∈ V := hxinv
      rw [show ((x⁻¹ : K) : E) = ((x : K) : E)⁻¹ from map_inv₀ K.val x] at this
      exact this
    have hU' : IsUnit (⟨((x : K) : E), hE.1⟩ : (Desingularization.LogRegularModels.localizationAt B Q).toSubring) :=
      hloc.map_nonunit ⟨((x : K) : E), hE.1⟩ hU
    obtain ⟨h0, hi⟩ := (isUnit_subring_iff_inv_mem hE.1).1 hU'
    exact ⟨hE.1, h0, hi⟩
  exact hW.2 R₁ h1 R₂ h2 O hval (hdom R₁ hl1) (hdom R₂ hl2)

theorem liesOver_of_trace {A₀ : Subalgebra k K} {p₀ : Ideal A₀} (hp₀ : p₀.IsPrime) {B : Subalgebra k E}
    {Q : Ideal B} (hQ : Q.IsPrime) (hAB : Statement.mapToExtension K A₀ ≤ B)
    (htr : ∀ b : K, b ∈ A₀ → ((b : E) ∈ Stages.idealSet Q ↔ b ∈ nonUnits (Desingularization.LogRegularModels.localizationAt A₀ p₀))) :
    Stages.LiesOverPoint K B Q (Desingularization.LogRegularModels.localizationAt A₀ p₀) := by
  have hunit : ∀ s : A₀, s ∉ p₀ → ((s : K) : E) ∉ Stages.idealSet Q := by
    intro s hs h
    have hN := (htr s s.2).1 h
    exact hN.2 ⟨InvariantIdeals.self_le_localizationAt A₀ p₀ s.2, InvariantIdeals.coe_ne_zero_of_not_mem hs, InvariantIdeals.inv_mem_localizationAt_of_not_mem s hs⟩
  have hinB : ∀ s : A₀, ((s : K) : E) ∈ B := fun s => hAB ⟨s, s.2, rfl⟩
  have hnQ : ∀ s : A₀, s ∉ p₀ → (⟨((s : K) : E), hinB s⟩ : B) ∉ Q := fun s hs hm => hunit s hs ⟨_, hm, rfl⟩
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, s, hs, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div hp₀).1 hx
    show K.val ((a : K) / s) ∈ Desingularization.LogRegularModels.localizationAt B Q
    rw [map_div₀, div_eq_mul_inv]
    exact (Desingularization.LogRegularModels.localizationAt B Q).mul_mem (InvariantIdeals.self_le_localizationAt B Q (hinB a)) (InvariantIdeals.inv_mem_localizationAt_of_not_mem _ (hnQ s hs))
  · rintro _ ⟨⟨x, hx, rfl⟩, hxU⟩
    have hxN : x ∈ nonUnits (Desingularization.LogRegularModels.localizationAt A₀ p₀) := by
      refine ⟨hx, fun hU => hxU ⟨⟨x, hx, rfl⟩, (map_ne_zero K.val).2 hU.2.1, ⟨x⁻¹, hU.2.2, map_inv₀ K.val x⟩⟩⟩
    obtain ⟨a, s, ha, hs, rfl⟩ := exists_quotient_of_mem_nonUnits_localizationAt hp₀ hxN
    have haN : (a : K) ∈ nonUnits (Desingularization.LogRegularModels.localizationAt A₀ p₀) := by
      have := quotient_mem_nonUnits_localizationAt hp₀ ha (show (1 : A₀) ∉ p₀ from fun h => hp₀.ne_top ((Ideal.eq_top_iff_one p₀).2 h))
      simpa using this
    obtain ⟨y, hyQ, hyE⟩ := (htr a a.2).2 haN
    have hy : y = ⟨((a : K) : E), hinB a⟩ := Subtype.ext hyE
    rw [hy] at hyQ
    show K.val ((a : K) / s) ∈ nonUnits (Desingularization.LogRegularModels.localizationAt B Q)
    rw [map_div₀]
    exact quotient_mem_nonUnits_localizationAt hQ (a := ⟨((a : K) : E), hinB a⟩) (b := ⟨((s : K) : E), hinB s⟩) hyQ (hnQ s hs)

variable (X : Model k K) (π : IdealSheaf k K)

theorem compatibleLocalFieldComparison_of (hLF : LocalFieldComparisonAtClosedPoint K X π) : CompatibleLocalFieldComparison K X π := by
  intro hk h0 hE halg hX Y hY x hx A₀ hA₀ hA₀Y hxA₀ C B'' Q'' hQ'' hAC hint hCB hBn hEt htrA
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨N, hNx, hfr, B₃, Q₃, hQ₃, hB''B₃, hNB₃, hB₃n, htr3, hEt3⟩ :=
    hLF hk h0 hE halg Y hY x hx A₀ hA₀ hA₀Y hxA₀ C B'' Q'' hQ'' hAC hint hCB hBn hEt htrA
  refine ⟨N, B₃, Q₃, ⟨hNx, hQ₃, hB''B₃, hNB₃, hB₃n, htr3, hEt3, ?_⟩, hfr⟩
  obtain ⟨W, hWm, hWo⟩ := hY
  have hWv : IsNormalVariety W := isNormalVariety_of_isNormalizedBlowupModel' hX hWm
  obtain ⟨p₀, hp₀, rfl⟩ := hxA₀
  have hl'' : Stages.LiesOverPoint K B'' Q'' (Desingularization.LogRegularModels.localizationAt A₀ p₀) :=
    liesOver_of_trace K hp₀ hQ'' (hAC.trans hCB) htrA
  have hl3 : Stages.LiesOverPoint K B₃ Q₃ (Desingularization.LogRegularModels.localizationAt A₀ p₀) := liesOver_of_le_of_inter_eq K hB''B₃ hQ₃ htr3 hl''
  obtain ⟨p₁, hp₁, hl1⟩ := liesOver_of_toE_le K (N.piece_le_etaleRing.trans hNB₃) hQ₃
  have hxeq : Desingularization.LogRegularModels.localizationAt A₀ p₀ = Desingularization.LogRegularModels.localizationAt N.piece p₁ :=
    pointsUnderPrimeEqual K W hWv _ (hWo.1 hx.1) _ (hWo.1 (N.spec_piece_subset ⟨p₁, hp₁, rfl⟩)) B₃ Q₃ hQ₃ hl3 hl1
  intro b hb
  refine mem_idealSet_iff_mem_nonUnits_of_liesOver K hQ₃ hl3 ?_ (hNB₃ (N.piece_le_etaleRing ⟨b, hb, rfl⟩))
  rw [hxeq]; exact InvariantIdeals.self_le_localizationAt N.piece p₁ hb

variable (F : Submodule K (Derivation k K K))

theorem chartFieldKummerForm_of_chartFieldInKummerFieldStep (hLF : LocalFieldComparisonAtClosedPoint K X π) (hAdj : UnitRootsInCompatibleNbhd K X π) (hs : ChartFieldInKummerFieldStep K F X π) :
    ChartFieldKummerForm K F X π :=
  chartFieldKummerForm_of_chartFieldClaim K F X π (chartFieldInKummerFieldBase_of_inputs K F X π (pointsUnderPrimeEqual K) (compatibleLocalFieldComparison_of K X π hLF) hAdj) hs

end Foliation.AllRanks.Global.FieldCriterion
