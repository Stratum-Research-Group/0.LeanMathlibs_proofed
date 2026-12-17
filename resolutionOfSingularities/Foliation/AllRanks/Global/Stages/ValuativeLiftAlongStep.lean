import Foliation.AllRanks.Global.Stages.DerivationLiftPieceKinds
import Foliation.AllRanks.Global.Stages.RootTransformStep
import Foliation.AllRanks.Global.InvariantIdeals.LogarithmicLatticeCriterion

noncomputable section

namespace Foliation.AllRanks.Global.Stages.DerivationLift

open Resolution Polynomial

universe u

set_option maxHeartbeats 1000000

section Lift

variable {E : Type u} [Field E]

def LiftsWithCoefficientsIn {M : Type u} [CommRing M] (Δ : DerivationDatum M) (π : M →+* E) (θ : E → E) (O : Set E) : Prop :=
  ∃ η : Fin Δ.rank → E, (∀ j, η j ∈ O) ∧ ∀ f, ∑ j, η j * π (Δ.derivation j f) = θ (π f)

theorem isDerivationAlong_sum {M : Type u} [CommRing M] (π : M →+* E) (Δ : DerivationDatum M) (η : Fin Δ.rank → E) :
    DerivationLift.IsDerivationAlong π (fun m => ∑ j, η j * π (Δ.derivation j m)) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · dsimp only
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [_root_.map_add, _root_.map_add, mul_add]
  · dsimp only
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, _root_.map_add, _root_.map_mul, _root_.map_mul]
    ring

theorem liftsWithCoefficientsIn_baseChange {M M' : Type u} [CommRing M] [CommRing M'] (Δ : DerivationDatum M) (σ : M →+* M')
    (D' : Fin Δ.rank → IntDerivation M') (hC : Δ.CompatibleDerivations σ D') (π : M →+* E) (π' : M' →+* E) (hπ : ∀ f, π' (σ f) = π f)
    (hU : DerivationAlongUnique σ π') {R : Type*} [CommRing R] [Algebra R E] (θ : Derivation R E E) (O : Set E)
    (h : LiftsWithCoefficientsIn Δ π θ O) : LiftsWithCoefficientsIn (Δ.baseChange σ D') π' θ O := by
  obtain ⟨η, hηO, hη⟩ := h
  refine ⟨η, hηO, fun m => ?_⟩
  have h0 : ∀ f, (∑ j, η j * π' ((Δ.baseChange σ D').derivation j (σ f))) - θ (π' (σ f)) = 0 := by
    intro f
    have : ∀ j : Fin Δ.rank, π' (D' j (σ f)) = π (Δ.derivation j f) := fun j => by
      rw [hC j f, hπ]
    show (∑ j, η j * π' (D' j (σ f))) - θ (π' (σ f)) = 0
    simp only [this, hπ, hη f, sub_self]
  exact sub_eq_zero.1 (hU _ (isDerivationAlong_sub (isDerivationAlong_sum π' (Δ.baseChange σ D') η) (isDerivationAlong_comp π' θ)) h0 m)

theorem liftsWithCoefficientsIn_ringEquiv {M1 M' : Type u} [CommRing M1] [CommRing M'] (ε : M1 ≃+* M') (Δ1 : DerivationDatum M1) (Δ' : DerivationDatum M')
    (hr : Δ'.rank = Δ1.rank) (hD : ∀ i f, Δ'.derivation (Fin.cast hr.symm i) (ε f) = ε (Δ1.derivation i f))
    (π1 : M1 →+* E) (π' : M' →+* E) (hπ : ∀ f, π' (ε f) = π1 f)
    {R : Type*} [CommRing R] [Algebra R E] (θ : Derivation R E E) (O : Set E)
    (h : LiftsWithCoefficientsIn Δ1 π1 θ O) : LiftsWithCoefficientsIn Δ' π' θ O := by
  obtain ⟨η, hηO, hη⟩ := h
  refine ⟨fun i => η (Fin.cast hr i), fun i => hηO _, fun m => ?_⟩
  obtain ⟨x, rfl⟩ := ε.surjective m
  rw [hπ, ← hη x]
  refine Fintype.sum_equiv (finCongr hr) _ _ (fun i => ?_)
  have hi : i = Fin.cast hr.symm (Fin.cast hr i) := by simp
  conv_lhs => rw [hi]
  rw [hD, Fin.cast_cast, Fin.cast_eq_self, hπ]
  simp

end Lift

section K1

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def nonnegValuationSubring (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) : ValuationSubring K' where
  carrier := {x | 0 ≤ μ x}
  mul_mem' := fun {a b} ha hb => by
    show 0 ≤ μ (a * b)
    rw [AddValuation.map_mul]; exact add_nonneg ha hb
  one_mem' := by show 0 ≤ μ 1; rw [AddValuation.map_one]
  add_mem' := fun {a b} ha hb => le_trans (le_min ha hb) (AddValuation.map_add μ a b)
  zero_mem' := by show 0 ≤ μ 0; rw [AddValuation.map_zero]; exact le_top
  neg_mem' := fun {a} ha => by show 0 ≤ μ (-a); rw [AddValuation.map_neg]; exact ha
  mem_or_inv_mem' := fun x => by
    by_cases hx : x = 0
    · left; show 0 ≤ μ x; rw [hx, AddValuation.map_zero]; exact le_top
    have hsum : μ x + μ x⁻¹ = 0 := by rw [← AddValuation.map_mul, mul_inv_cancel₀ hx, AddValuation.map_one]
    by_contra hcon
    simp only [not_or] at hcon
    have h1 : μ x < 0 := lt_of_not_ge hcon.1
    have h2 : μ x⁻¹ < 0 := lt_of_not_ge hcon.2
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h1)
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h2)
    rw [← ha, ← hb] at hsum
    rw [← ha] at h1
    rw [← hb] at h2
    have hab : a + b = 0 := by exact_mod_cast hsum
    have ha0 : a < 0 := by exact_mod_cast h1
    have hb0 : b < 0 := by exact_mod_cast h2
    omega

theorem mem_nonnegValuationSubring {K' : IntermediateField k E} {μ : AddValuation K' (WithTop ℤ)} (x : K') :
    x ∈ nonnegValuationSubring K' μ ↔ 0 ≤ μ x := Iff.rfl

def derivationRestrict (K' : IntermediateField k E) (θ : Derivation k E E) (h : ∀ a ∈ K', θ a ∈ K') :
    Derivation ℤ K' K' :=
  Derivation.mk'
    (AddMonoidHom.toIntLinearMap
      { toFun := fun x => ⟨θ x, h x x.2⟩
        map_zero' := Subtype.ext (by simp)
        map_add' := fun x y => Subtype.ext (by simp) })
    (fun a b => Subtype.ext (by
      show θ ((a : E) * b) = _
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      rfl))

theorem derivationRestrict_apply (K' : IntermediateField k E) (θ : Derivation k E E) (h : ∀ a ∈ K', θ a ∈ K') (x : K') :
    ((derivationRestrict K' θ h x : K') : E) = θ x := rfl

theorem liftsWithCoefficientsIn_kummerChart [CharZero k] [IsAlgClosed k] [IsAlgClosed E] (K' : IntermediateField k E)
    (μ : AddValuation K' (WithTop ℤ)) (hdiv : Statement.CompleteModels.IsDivisorial k μ) (θ : Derivation k E E)
    (hθ : θ ∈ InvariantIdeals.valuationLogDerivations K' μ) {M : Type u} [CommRing M] (Δ : DerivationDatum M) {r : ℕ} (hr : Δ.rank = r)
    (ci : BlowupChartData M r) (v : List ℚ) (hH : ci.ChartHypotheses Δ hr v) (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway) (hExt : ci.IsActionExtension Δ hr Dt)
    (D1 : DerivationDatum ci.chartRing) (hCD : ci.IsChartDatum Δ hr Dt D1) (π : M →+* E) (π1 : ci.chartRing →+* E)
    (hπ : ∀ f, π1 (algebraMap M ci.chartRing f) = π f) (hs : π1 ci.radicalInChart ≠ 0)
    (hπ1O : ∀ m, π1 m ∈ InvariantIdeals.valuationRingIn K' μ) (h : LiftsWithCoefficientsIn Δ π θ (InvariantIdeals.valuationRingIn K' μ)) :
    LiftsWithCoefficientsIn D1 π1 θ (InvariantIdeals.valuationRingIn K' μ) := by
  classical
  have hπK : ∀ m, π m ∈ K' := fun m => by rw [← hπ]; exact (hπ1O _).1
  let πK : M →+* K' := π.codRestrict K' hπK
  let π1K : ci.chartRing →+* K' := π1.codRestrict K' (fun m => (hπ1O m).1)
  let θK := derivationRestrict K' θ hθ.1
  have hcomp : ∀ f, π1K (algebraMap M ci.chartRing f) = πK f := fun f => Subtype.ext (hπ f)
  have hsK : π1K ci.radicalInChart ≠ 0 := fun h0 => hs (congrArg Subtype.val h0)
  have hOv : ∀ m, π1K m ∈ nonnegValuationSubring K' μ := fun m => (hπ1O m).2
  have hprem : ∀ g ∈ nonnegValuationSubring K' μ, ∃ h ∈ nonnegValuationSubring K' μ, θK g = g * h := by
    intro g hg
    by_cases hg0 : g = 0
    · refine ⟨0, (nonnegValuationSubring K' μ).zero_mem, ?_⟩
      rw [hg0, mul_zero, _root_.map_zero]
    · have hgE : (g : E) ≠ 0 := fun h0 => hg0 (Subtype.ext h0)
      obtain ⟨hm, hv⟩ := ((InvariantIdeals.mem_valuationLogDerivations_iff_dlog k E K' μ hdiv θ hθ.1).1 hθ) g g.2 hgE
      refine ⟨⟨_, hm⟩, hv, Subtype.ext ?_⟩
      show θ (g : E) = (g : E) * (θ g / g)
      field_simp
  obtain ⟨η, hηO, hη⟩ := h
  have hL : LiftInValuationSpan (E := K') Δ πK θK (nonnegValuationSubring K' μ) := by
    refine ⟨fun j => ⟨η j, (hηO j).1⟩, fun j => (hηO j).2, fun f => Subtype.ext ?_⟩
    rw [IntermediateField.coe_sum]
    simp only [IntermediateField.coe_mul]
    exact hη f
  obtain ⟨η', hη'O, hη'⟩ := liftInValuationSpanStep_holds Δ hr ci v hH πK π1K hcomp hsK Dt hExt D1 hCD (nonnegValuationSubring K' μ) hOv θK
    hprem hL
  refine ⟨fun j => (η' j : E), fun j => ⟨(η' j).2, hη'O j⟩, fun f => ?_⟩
  have := congrArg Subtype.val (hη' f)
  rw [IntermediateField.coe_sum] at this
  simp only [IntermediateField.coe_mul] at this
  exact this

end K1

end Foliation.AllRanks.Global.Stages.DerivationLift

end
