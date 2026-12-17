import Foliation.AllRanks.Global.Assembly.FreeTangentModuleSplit
import Foliation.AllRanks.Global.Assembly.PrincipalizedSpecFirstClauses
import Foliation.AllRanks.Global.LocalGoodness.LogTangentLocalisation
import Foliation.AllRanks.Local.GoodLocus.RegularClosedPointOnModel

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels RationalCharts Foliation.Compat.Torification Foliation.Curves.GlobalStep Foliation.CodimOne.PowerSeries

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.Assembly

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem derivation_finsetSum_apply {A : Type*} [CommRing A] [Algebra k A] {ι : Type*} (s : Finset ι)
    (δ : ι → Derivation k A A) (a : A) : (∑ i ∈ s, δ i) a = ∑ i ∈ s, δ i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

theorem mem_of_forall_isMaximal_fraction (B : Subalgebra k E) (z : E)
    (h : ∀ m : Ideal B, m.IsMaximal → ∃ a b : B, b ∉ m ∧ z = (a : E) / b) : z ∈ B := by
  let I : Ideal B :=
    { carrier := {b | (b : E) * z ∈ B}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq, Subalgebra.coe_add, add_mul] at *
        exact add_mem ha hb
      zero_mem' := by simp
      smul_mem' := by
        intro c a ha
        simp only [Set.mem_setOf_eq, smul_eq_mul, Subalgebra.coe_mul, mul_assoc] at *
        exact mul_mem c.2 ha }
  by_cases hI : I = ⊤
  · have h1 : (1 : B) ∈ I := by rw [hI]; exact Submodule.mem_top
    have h2 : ((1 : B) : E) * z ∈ B := h1
    simpa using h2
  · obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨a, b, hb, hz⟩ := h m hm
    have hb0 : (b : E) ≠ 0 := by
      intro h0
      apply hb
      have : b = 0 := Subtype.ext h0
      rw [this]; exact m.zero_mem
    have : b ∈ I := by
      show (b : E) * z ∈ B
      rw [hz, mul_div_cancel₀ _ hb0]
      exact a.2
    exact (hb (hIm this)).elim

theorem derivation_preserves_of_forall_isMaximal (B : Subalgebra k E) (θ : Derivation k E E)
    (h : ∀ m : Ideal B, m.IsMaximal → ∀ z ∈ localizationAt B m, θ z ∈ localizationAt B m) :
    ∀ b ∈ B, θ b ∈ B := by
  intro b hb
  apply mem_of_forall_isMaximal_fraction B
  intro m hm
  haveI := hm.isPrime
  have hbm : b ∈ localizationAt B m := Algebra.subset_adjoin ⟨⟨b, hb⟩, 1, fun h1 => hm.ne_top
    ((Ideal.eq_top_iff_one _).2 h1), by simp⟩
  have h1 := h m hm b hbm
  have h2 : θ b ∈ (localizationAt B m : Set E) := h1
  rw [Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet] at h2
  exact h2

variable [CharZero k]

set_option maxHeartbeats 2000000 in

theorem exists_tangentModule_basis_of_conclusions (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) (F : Submodule K (Derivation k K K))
    (D : Subalgebra k E) (hKD : K ≤ InvariantIdeals.fractionFieldIn D) (f : D) (hG : InvariantIdeals.LogDerivationsFreeOfRank K F D {(f : E)})
    (Bq : Subalgebra k E) (hDB : D ≤ Bq) (hBfr : ∀ z ∈ Bq, ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ z = a / b)
    {r : ℕ} (x : Fin r → Bq)
    (hPL : ∀ θ ∈ InvariantIdeals.foliationLogDerivationExtensions K F D {(f : E)}, (∀ b ∈ Bq, θ b ∈ Bq) ∧ ∀ l, ∃ b ∈ Bq, θ (x l : E) = b * x l)
    (hsp : ∀ V ∈ logFoliationOn K F Bq x, ∃ (n : ℕ) (c : Fin n → E) (δ : Fin n → Derivation k E E),
      (∀ j, c j ∈ Bq) ∧ (∀ j, δ j ∈ InvariantIdeals.foliationLogDerivationExtensions K F D {(f : E)}) ∧
      ∀ b : Bq, ((V b : Bq) : E) = ∑ j, c j * δ j (b : E)) :
    Nonempty (Module.Basis (Fin (Module.finrank K F)) Bq (logFoliationOn K F Bq x)) := by
  classical
  haveI : Module.Free D (InvariantIdeals.foliationLogDerivations K F D {(f : E)}) := hG.1
  haveI : Module.Finite D (InvariantIdeals.foliationLogDerivations K F D {(f : E)}) := hG.2.1
  let bT := Module.finBasisOfFinrankEq D (InvariantIdeals.foliationLogDerivations K F D {(f : E)}) hG.2.2
  let bE : Module.Basis (Fin (Module.finrank K F)) D (LocalGoodness.logDerivationExtensionSubmodule K F D {(f : E)}) :=
    bT.map (LocalGoodness.restrictLinearEquiv K hK F D {(f : E)} hKD).symm
  let θ : Fin (Module.finrank K F) → Derivation k E E := fun i => (bE i : Derivation k E E)
  have hθT : ∀ i, θ i ∈ InvariantIdeals.foliationLogDerivationExtensions K F D {(f : E)} := fun i => (bE i).2
  have hθB : ∀ i, ∀ b ∈ Bq, θ i b ∈ Bq := fun i => (hPL _ (hθT i)).1
  have hθlog : ∀ i l, ∃ b ∈ Bq, θ i (x l : E) = b * x l := fun i => (hPL _ (hθT i)).2
  have hθF : ∀ i, θ i ∈ extendedFoliation K F := fun i => ((InvariantIdeals.mem_foliationLogDerivationExtensions_iff K F D _ _).1 (hθT i)).1
  have hmem : ∀ i, InvariantIdeals.restrictDerivationSubalgebra Bq (θ i) (hθB i) ∈ logFoliationOn K F Bq x := by
    intro i
    refine Submodule.mem_inf.2 ⟨fun l => ?_, ⟨θ i, hθF i, fun s => rfl⟩⟩
    obtain ⟨b, hb, he⟩ := hθlog i l
    refine Ideal.mem_span_singleton'.2 ⟨⟨b, hb⟩, Subtype.ext ?_⟩
    show b * ((x l : Bq) : E) = θ i ((x l : Bq) : E)
    rw [he]
  let v : Fin (Module.finrank K F) → logFoliationOn K F Bq x := fun i => ⟨_, hmem i⟩
  have hv : ∀ (g : Fin (Module.finrank K F) → Bq) (b : Bq),
      ((((∑ i, g i • v i : logFoliationOn K F Bq x) : Derivation k Bq Bq) b : Bq) : E) = ∑ i, (g i : E) * θ i b := by
    intro g b
    rw [Submodule.coe_sum, derivation_finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
    rfl

  have hli : LinearIndependent Bq v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : ∀ b : Bq, ∑ i, (g i : E) * θ i b = 0 := by
      intro b
      rw [← hv g b, hg]
      rfl
    have hΘ : (∑ i, (g i : E) • θ i) = 0 := by
      apply InvariantIdeals.derivation_ext_of_agree_on_chart K hK D hKD
      intro c hc
      rw [derivation_finsetSum_apply, Derivation.zero_apply]
      simpa [Derivation.smul_apply, smul_eq_mul] using h0 ⟨c, hDB hc⟩

    have hfr : ∀ i, ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ (g i : E) = a / b := fun i => hBfr _ (g i).2
    choose a ha bb hb hb0 he using hfr
    let s : E := ∏ i, bb i
    have hsD : s ∈ D := prod_mem fun i _ => hb i
    have hs0 : s ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hb0 i
    have hsg : ∀ i, s * (g i : E) ∈ D := by
      intro i
      have : s = bb i * ∏ j ∈ Finset.univ.erase i, bb j :=
        (Finset.mul_prod_erase Finset.univ bb (Finset.mem_univ i)).symm
      rw [he i, this, mul_comm (bb i), mul_assoc, mul_div_cancel₀ _ (hb0 i)]
      exact mul_mem (prod_mem fun j _ => hb j) (ha i)
    let d : Fin (Module.finrank K F) → D := fun i => ⟨s * (g i : E), hsg i⟩
    have hd : ∑ i, d i • bE i = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero]
      have e1 : ∀ i, ((d i • bE i : LocalGoodness.logDerivationExtensionSubmodule K F D {(f : E)}) : Derivation k E E) = s • ((g i : E) • θ i) :=
        fun i => Derivation.ext fun z => by
          show (s * (g i : E)) * θ i z = s * ((g i : E) * θ i z)
          ring
      simp only [e1]
      rw [← Finset.smul_sum, hΘ, smul_zero]
    intro i
    have := Fintype.linearIndependent_iff.1 bE.linearIndependent d hd i
    have h2 : s * (g i : E) = 0 := congrArg Subtype.val this
    have h3 : (g i : E) = 0 := (mul_eq_zero.1 h2).resolve_left hs0
    exact Subtype.ext h3

  have hspan : ⊤ ≤ Submodule.span Bq (Set.range v) := by
    rintro ⟨V, hV⟩ -
    obtain ⟨n, c, δ, hc, hδ, hVe⟩ := hsp V hV
    let ρr : Fin n → Fin (Module.finrank K F) → D := fun j => bE.repr ⟨δ j, hδ j⟩
    have hδe : ∀ j, δ j = ∑ i, ((ρr j i : D) : E) • θ i := by
      intro j
      have h := congrArg (fun t : LocalGoodness.logDerivationExtensionSubmodule K F D {(f : E)} => (t : Derivation k E E)) (bE.sum_repr ⟨δ j, hδ j⟩)
      simp only [Submodule.coe_sum] at h
      rw [← h]
      exact Finset.sum_congr rfl fun i _ => Derivation.ext fun _ => rfl
    let g : Fin (Module.finrank K F) → Bq := fun i =>
      ⟨∑ j, c j * ((ρr j i : D) : E), sum_mem fun j _ => mul_mem (hc j) (hDB (ρr j i).2)⟩
    have hVeq : (⟨V, hV⟩ : logFoliationOn K F Bq x) = ∑ i, g i • v i := by
      apply Subtype.ext
      apply Derivation.ext
      intro b
      apply Subtype.ext
      rw [hv g b, hVe b]
      simp only [hδe, derivation_finsetSum_apply, Derivation.smul_apply, smul_eq_mul, g]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hVeq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Module.Basis.mk hli hspan⟩

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

open Assembly

theorem freeStronglyGoodTangentModule_of_four_conclusions (h1 : TangentFormsPreserveChartRing.{u}) (h2 : TangentFormsLogarithmicAlongBoundary.{u}) (h3 : TangentModuleSpannedByForms.{u}) (h4 : TangentModuleStronglyGoodAtMaximal.{u}) :
    FreeStronglyGoodTangentModule.{u} := by
  intro R hR P hP k E _ _ _ _ _ _ K hK F hF L hKL D hD hDi hDL hLf hDK f hf0 hσ hsm hG hSG Bq r x hDB hBfg hBsm
    hloc hT1 hT2
  have H : FreeTangentModuleHypotheses R P k E K F L D hD f Bq r x :=
    ⟨hR, hP, hK, hF, hKL, hDi, hDL, hLf, hDK, hf0, hσ, hsm, hG, hSG, hDB, hBfg, hBsm, hloc, hT1, hT2⟩
  have hPL : ∀ θ ∈ InvariantIdeals.foliationLogDerivationExtensions K F D {(f : E)}, (∀ b ∈ Bq, θ b ∈ Bq) ∧ ∀ l, ∃ b ∈ Bq, θ (x l : E) = b * x l :=
    fun θ hθ => ⟨h1 R P k E K F L D hD f Bq r x H θ hθ, h2 R P k E K F L D hD f Bq r x H θ hθ⟩
  have hsp := h3 R P k E K F L D hD f Bq r x H
  have hKD : K ≤ InvariantIdeals.fractionFieldIn D := by
    intro z hz
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hLf z (hKL hz)
    exact div_mem (IntermediateField.subset_adjoin k _ ha) (IntermediateField.subset_adjoin k _ hb)
  have hBfr : ∀ z ∈ Bq, ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ z = a / b := by
    intro z hz
    obtain ⟨m, hm⟩ := Ideal.exists_maximal Bq
    haveI := hm.isPrime
    have hO : Curves.GaloisCharts.IsLocalRingOfPiece k Bq (localizationAt Bq m) := ⟨m, hm.isPrime, Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet Bq m⟩
    have hzO : z ∈ localizationAt Bq m := Algebra.subset_adjoin ⟨⟨z, hz⟩, 1, fun h1 => hm.ne_top
      ((Ideal.eq_top_iff_one _).2 h1), by simp⟩
    exact resolvedLocalRingsInFractionField R hR P hP k E K hK D hD hDi hDK f hf0 hσ _ (hloc _ hO) z hzO
  have hB := exists_tangentModule_basis_of_conclusions K hK F D hKD f hG.1 Bq hDB hBfr x hPL hsp
  exact ⟨hB, h4 R P k E K F L D hD f Bq r x H hPL hsp hB⟩

end Foliation.AllRanks.Global.Assembly
