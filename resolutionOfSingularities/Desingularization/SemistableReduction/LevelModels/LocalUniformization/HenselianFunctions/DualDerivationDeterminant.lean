import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StandardEtaleSeparability
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.JacobianDeterminantMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MonomialDivisor
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogJacobians
namespace DerivationTransport

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1}

theorem derivation_mem_of_mem_adjoin_groundValuationRing {E : IntermediateField k Ω} (D : Derivation k E Ω)
    (P : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) {S : Set Ω}
    (hSK : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) S ≤ E.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))
    (hSP : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) S ≤ P)
    (hgen : ∀ s (hs : s ∈ S), D ⟨s, hSK (Algebra.subset_adjoin hs)⟩ ∈ P) :
    ∀ x (hx : x ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) S), D ⟨x, hSK hx⟩ ∈ P := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hgen x hx
  | algebraMap r =>
    have : (⟨algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω r, hSK (Subalgebra.algebraMap_mem _ r)⟩ : E) =
        algebraMap k E (r : k) := rfl
    rw [this, D.map_algebraMap]; exact zero_mem _
  | add x y hx hy ihx ihy =>
    have : (⟨x + y, hSK (add_mem hx hy)⟩ : E) = ⟨x, hSK hx⟩ + ⟨y, hSK hy⟩ := rfl
    rw [this, map_add]; exact add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    have : (⟨x * y, hSK (mul_mem hx hy)⟩ : E) = ⟨x, hSK hx⟩ * ⟨y, hSK hy⟩ := rfl
    rw [this, D.leibniz]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
    exact add_mem (mul_mem (hSP hx) ihy) (mul_mem (hSP hy) ihx)

theorem det_dualDerivation_mem_ring_and_isMonomial [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hw : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω))
    (hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω))
    (X : ChartTower p K a FF ℓA) (Y : PushedEmbedding X) {m : ℕ} (b : Fin m → Ω) (r : Fin m → ℝ≥0)
    (hr : ∀ i, 0 < r i ∧ r i < 1)
    (hb : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b r)
    (Qb : adjoinParams (adjoinParams K ![Y.u]) b →ₐ[k] Ω)
    (hQ : ∀ (f : adjoinParams K ![Y.u]) (f' : adjoinParams (adjoinParams K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f)
    (hQb : ∀ i (f' : adjoinParams (adjoinParams K ![Y.u]) b), (f' : Ω) = b i → Qb f' = b i)
    (R₁ : ValuationChart (normValuation Ω) Qb.fieldRange)
    (h3 : ∀ f : adjoinParams (adjoinParams K ![Y.u]) b, (f : Ω) ∈ X.C₃.R → Qb f ∈ R₁.R ∧ (X.C₃.IsMonomial f → R₁.IsMonomial (Qb f)))
    (hMu : R₁.IsMonomial Y.u) (hMb : ∀ i, R₁.IsMonomial (b i))
    (A₁ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hC1 : (X.C₁.R : Set Ω) = localizationAtCenter (normValuation Ω) A₁)
    (hDen : R₁.HasMonomialDenominatorsOver (((A₁ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert Y.u (Set.range b))).comap
      ((adjoinParams (adjoinParams K ![Y.u]) b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Qb)))
    (e : X.C₁.CoordinateIndex ⊕ Fin (m + 1) ≃ R₁.CoordinateIndex) (d : R₁.CoordinateIndex → Derivation k Qb.fieldRange Ω)
    (τ ν : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Qb.fieldRange) (hd : R₁.IsDualDerivationBasis d)
    (hτ : ∀ i (f : adjoinParams (adjoinParams K ![Y.u]) b), (f : Ω) = X.C₁.coord i → (τ (Sum.inl i) : Ω) = Qb f)
    (hν : ∀ i (f : adjoinParams (adjoinParams K ![Y.u]) b), (f : Ω) = X.C₁.logScale i → (ν (Sum.inl i) : Ω) = Qb f)
    (hj : ∀ j, (τ (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j ∧
      (ν (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j) :
    Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω)) ∈ R₁.R ∧
      R₁.IsMonomial (Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω))) := by
  classical
  have hDF := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.dualDerivationsExist hw
  obtain ⟨ht, θ, G, hG⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.chartHasStandardPresentation hw K X.C₁
  have hKE : K ≤ (adjoinParams (adjoinParams K ![Y.u]) b) := le_trans le_sup_left le_sup_left
  have huK : Y.u ∈ adjoinParams K ![Y.u] := le_sup_right (a := K) (subset_adjoin k _ ⟨0, rfl⟩)
  have huE : Y.u ∈ (adjoinParams (adjoinParams K ![Y.u]) b) := le_sup_left (b := adjoin k (Set.range b)) huK
  have hbE : ∀ i, b i ∈ (adjoinParams (adjoinParams K ![Y.u]) b) := fun i => le_sup_right (a := adjoinParams K ![Y.u]) (subset_adjoin k _ ⟨i, rfl⟩)
  have hle13 : X.C₁.IsRefinedBy X.C₃ := ((X.h₂ true).le).trans (X.h₃ true).le
  set z : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Ω := Sum.elim X.C₁.coord (Fin.cons Y.u b : Fin (m + 1) → Ω) with hz
  set nz : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Ω := Sum.elim X.C₁.logScale (Fin.cons Y.u b : Fin (m + 1) → Ω) with hnz
  have hconsE : ∀ j, (Fin.cons Y.u b : Fin (m + 1) → Ω) j ∈ (adjoinParams (adjoinParams K ![Y.u]) b) := by
    intro j; refine Fin.cases ?_ (fun i => ?_) j
    · simpa using huE
    · simpa using hbE i
  have hcons : ∀ j, Qb ⟨_, hconsE j⟩ = (Fin.cons Y.u b : Fin (m + 1) → Ω) j := by
    intro j; refine Fin.cases ?_ (fun i => ?_) j
    · rw [hQ ⟨Y.u, huK⟩ _ (by simp), Y.Q_u _ rfl]; simp
    · rw [hQb i _ (by simp)]; simp
  have hnuR : ∀ i, X.C₁.logScale i ∈ X.C₁.R := by
    rintro (i | i)
    · exact (X.C₁.x_mem i).1
    · exact X.C₁.R.one_mem
  have hzE : ∀ i, z i ∈ (adjoinParams (adjoinParams K ![Y.u]) b) := by
    rintro (i | j)
    · exact hKE (X.C₁.mem_field_of_mem_ring (X.C₁.coord_mem i))
    · exact hconsE j
  have hnE : ∀ i, nz i ∈ (adjoinParams (adjoinParams K ![Y.u]) b) := by
    rintro (i | j)
    · exact hKE (X.C₁.mem_field_of_mem_ring (hnuR i))
    · exact hconsE j
  have hind := algebraicIndependent_coord_gaussVariable_gaussTuple X Y b r hr hb ht
  have hEz : (adjoinParams (adjoinParams K ![Y.u]) b) ≤ K ⊔ IntermediateField.adjoin k (Set.range z) := by
    have hz' : ∀ j, (Fin.cons Y.u b : Fin (m + 1) → Ω) j ∈ K ⊔ IntermediateField.adjoin k (Set.range z) :=
      fun j => le_sup_right (a := K) (IntermediateField.subset_adjoin k _ ⟨Sum.inr j, rfl⟩)
    refine sup_le (sup_le le_sup_left ?_) ?_ <;> rw [IntermediateField.adjoin_le_iff] <;> rintro _ ⟨i, rfl⟩
    · fin_cases i; simpa using hz' 0
    · simpa using hz' i.succ
  have hsep := isSeparable_adjoin_of_isStandardEtalePresentation X.C₁ hG z Sum.inl (fun _ => rfl) (adjoinParams (adjoinParams K ![Y.u]) b) hEz
  choose D hDz hDE using fun j => exists_derivation_dual_of_algebraicIndependent hind hzE hsep j (nz j) (hnE j)
  have hDval : ∀ j (x : (adjoinParams (adjoinParams K ![Y.u]) b)) i, (x : Ω) = z i → D j x = if i = j then nz j else 0 := by
    intro j x i hx
    have : x = ⟨z i, hzE i⟩ := Subtype.ext hx
    subst this
    exact hDz j i _
  set D' : (X.C₁.CoordinateIndex ⊕ Fin (m + 1)) → Derivation k Qb.fieldRange Ω := fun j => transportDerivation Qb (D j) (hDE j) with hD'
  have hQcongr : ∀ (x c : Ω) (hx : x ∈ (adjoinParams (adjoinParams K ![Y.u]) b)) (hc : c ∈ (adjoinParams (adjoinParams K ![Y.u]) b)), x = c →
      Qb ⟨x, hx⟩ = Qb ⟨c, hc⟩ := by
    rintro x c hx hc rfl; rfl
  have hτz : ∀ i, (τ i : Ω) = Qb ⟨z i, hzE i⟩ := by
    rintro (i | j)
    · exact hτ i _ rfl
    · rw [(hj j).1]; exact (hcons j).symm
  have hνz : ∀ i, (ν i : Ω) = Qb ⟨nz i, hnE i⟩ := by
    rintro (i | j)
    · exact hν i _ rfl
    · rw [(hj j).2]; exact (hcons j).symm
  have hD'τ : ∀ j i, D' j (τ i) = if i = j then (ν i : Ω) else 0 := by
    intro j i
    have hc : (if i = j then nz j else 0) ∈ (adjoinParams (adjoinParams K ![Y.u]) b) := by
      split_ifs
      · exact hnE j
      · exact zero_mem _
    rw [hD', transportDerivation_apply Qb (D j) (hDE j) ⟨z i, hzE i⟩ (τ i) (hτz i), hQcongr _ _ _ hc (hDz j i (hzE i))]
    split_ifs with h
    · subst h; rw [hνz]
    · show Qb 0 = 0
      exact map_zero Qb
  have hν0 : ∀ i, (ν i : Ω) ≠ 0 := by
    rintro (i | j)
    · rw [hνz]
      exact (map_ne_zero Qb).2 fun h => logScale_ne_zero X.C₁ i (congrArg Subtype.val h)
    · rw [(hj j).2]
      refine Fin.cases ?_ (fun l => ?_) j
      · simpa using hMu.ne_zero
      · simpa using (hMb l).ne_zero
  have hR1 := (hDF Qb.fieldRange R₁).2 d hd
  have hcase : ∀ i, ((τ i : Ω) = ν i ∧ R₁.IsMonomial (τ i : Ω)) ∨ ((ν i : Ω) = 1 ∧ (τ i : Ω) ∈ R₁.R) := by
    rintro ((i | i) | j)
    · left
      have hx : X.C₁.x i ∈ (adjoinParams (adjoinParams K ![Y.u]) b) := hKE (X.C₁.mem_field_of_mem_ring (X.C₁.x_mem i).1)
      have e1 : (τ (Sum.inl (Sum.inl i)) : Ω) = Qb ⟨X.C₁.x i, hx⟩ := hτ _ _ rfl
      have e2 : (ν (Sum.inl (Sum.inl i)) : Ω) = Qb ⟨X.C₁.x i, hx⟩ := hν _ _ rfl
      refine ⟨e1.trans e2.symm, ?_⟩
      rw [e1]
      exact (h3 ⟨X.C₁.x i, hx⟩ (hle13.ring_le (X.C₁.x_mem i).1)).2 (hle13.isMonomial (X.C₁.isMonomial_boundaryCoord i))
    · right
      have ht' : X.C₁.coord (Sum.inr i) ∈ (adjoinParams (adjoinParams K ![Y.u]) b) := hKE (X.C₁.mem_field_of_mem_ring (X.C₁.coord_mem _))
      refine ⟨?_, ?_⟩
      · rw [hν (Sum.inr i) 1 (by simp [ValuationChart.logScale])]; exact map_one Qb
      · rw [hτ (Sum.inr i) ⟨_, ht'⟩ rfl]
        exact (h3 ⟨_, ht'⟩ (hle13.ring_le (X.C₁.coord_mem (Sum.inr i)))).1
    · left
      refine ⟨(hj j).1.trans (hj j).2.symm, ?_⟩
      rw [(hj j).1]
      refine Fin.cases ?_ (fun l => ?_) j
      · simpa using hMu
      · simpa using hMb l
  have hA : ∀ i l, d l (τ i) / (ν i : Ω) ∈ R₁.R := by
    intro i l
    rcases hcase i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1]; exact logDeriv_mem_ring_of_isMonomial hDF R₁ hd l (τ i) h2
    · rw [h1, div_one]; exact hR1.1 l (τ i) h2
  set τ₁ : R₁.CoordinateIndex → Qb.fieldRange := fun l => ⟨R₁.coord l, R₁.mem_field_of_mem_ring (R₁.coord_mem l)⟩ with hτ₁
  have hid : ∀ i j, ∑ l, d l (τ i) / (ν i : Ω) * (D' j (τ₁ l) / R₁.logScale l) = if i = j then 1 else 0 := by
    intro i j
    have h := hR1.2.2.2.2 (D' j) τ₁ (fun _ => rfl) (τ i)
    rw [hD'τ j i] at h
    have : ∑ l, d l (τ i) / (ν i : Ω) * (D' j (τ₁ l) / R₁.logScale l) =
        (∑ l, D' j (τ₁ l) / R₁.logScale l * d l (τ i)) / ν i := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun l _ => ?_; ring
    rw [this, ← h]
    split_ifs
    · exact div_self (hν0 i)
    · exact zero_div _
  set M : Matrix (X.C₁.CoordinateIndex ⊕ Fin (m + 1)) (X.C₁.CoordinateIndex ⊕ Fin (m + 1)) Ω :=
    Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω) with hM
  set Nm : Matrix (X.C₁.CoordinateIndex ⊕ Fin (m + 1)) (X.C₁.CoordinateIndex ⊕ Fin (m + 1)) Ω :=
    Matrix.of fun j l => D' j (τ₁ (e l)) / R₁.logScale (e l) with hNm
  have hMN : M * Nm.transpose = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Nm, Matrix.of_apply, Matrix.one_apply]
    exact (Equiv.sum_comp e (fun l => d l (τ i) / (ν i : Ω) * (D' j (τ₁ l) / R₁.logScale l))).trans (hid i j)
  have hdet : M.det * Nm.det = 1 := by
    rw [← Matrix.det_transpose Nm, ← Matrix.det_mul, hMN, Matrix.det_one]
  set T := Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((X.C₁.R : Set Ω) ∪ insert Y.u (Set.range b)) with hT
  have hTLeAdjoin : T ≤ (adjoinParams (adjoinParams K ![Y.u]) b).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | rfl | ⟨i, rfl⟩)
    · exact hKE (X.C₁.mem_field_of_mem_ring hx)
    · exact huE
    · exact hbE i
  have hC1T : ∀ x ∈ X.C₁.R, x ∈ T := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have huR : Y.u ∈ R₁.R := by
    refine hDen.1 (Subalgebra.mem_map.2 ⟨⟨Y.u, huE⟩, (Subalgebra.mem_comap _ _ _).2 ?_, ?_⟩)
    · exact le_sup_right (a := A₁) (Algebra.subset_adjoin (Set.mem_insert _ _))
    · exact (hcons 0).trans (by simp)
  have hbR : ∀ i, b i ∈ R₁.R := by
    intro i
    refine hDen.1 (Subalgebra.mem_map.2 ⟨⟨b i, hbE i⟩, (Subalgebra.mem_comap _ _ _).2 ?_, hQb i _ rfl⟩)
    exact le_sup_right (a := A₁) (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  have hQT : ∀ x (hx : x ∈ T), Qb ⟨x, hTLeAdjoin hx⟩ ∈ R₁.R := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | rfl | ⟨i, rfl⟩
      · exact (h3 _ (hle13.ring_le hx)).1
      · have : Qb ⟨Y.u, hTLeAdjoin (Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _)))⟩ = Y.u :=
          (hcons 0).trans (by simp)
        rw [this]; exact huR
      · rw [hQb i _ rfl]; exact hbR i
    | algebraMap r =>
      show Qb (algebraMap k (adjoinParams (adjoinParams K ![Y.u]) b) r) ∈ R₁.R
      rw [Qb.commutes]; exact R₁.R.algebraMap_mem r
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, hTLeAdjoin (add_mem hx hy)⟩ : adjoinParams (adjoinParams K ![Y.u]) b) = ⟨x, hTLeAdjoin hx⟩ + ⟨y, hTLeAdjoin hy⟩ := rfl
      rw [this, map_add]; exact add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      have : (⟨x * y, hTLeAdjoin (mul_mem hx hy)⟩ : adjoinParams (adjoinParams K ![Y.u]) b) = ⟨x, hTLeAdjoin hx⟩ * ⟨y, hTLeAdjoin hy⟩ := rfl
      rw [this, map_mul]; exact mul_mem ihx ihy
  have hnT : ∀ j, nz j ∈ T := by
    rintro (i | j)
    · exact hC1T _ (hnuR i)
    · refine Fin.cases ?_ (fun l => ?_) j
      · rw [hnz]; simp only [Sum.elim_inr, Fin.cons_zero]
        exact Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _))
      · rw [hnz]; simp only [Sum.elim_inr, Fin.cons_succ]
        exact Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ ⟨l, rfl⟩))
  obtain ⟨dC, hdC⟩ := (hDF K X.C₁).1
  have hC1d := (hDF K X.C₁).2 dC hdC
  have hDK : ∀ j (s : Ω) (hs : s ∈ X.C₁.R), D j ⟨s, hKE (X.C₁.mem_field_of_mem_ring hs)⟩ ∈ X.C₁.R := by
    intro j s hs
    have h := hC1d.2.2.2.2 (restrictDerivation hKE (D j)) (coordInField X.C₁) (fun _ => rfl) ⟨s, X.C₁.mem_field_of_mem_ring hs⟩
    rw [restrictDerivation_apply] at h
    rw [show (⟨s, hKE (X.C₁.mem_field_of_mem_ring hs)⟩ : adjoinParams (adjoinParams K ![Y.u]) b) =
      IntermediateField.inclusion hKE ⟨s, X.C₁.mem_field_of_mem_ring hs⟩ from rfl, h]
    refine sum_mem fun i _ => mul_mem ?_ (hC1d.1 i _ hs)
    rw [restrictDerivation_apply, hDval j _ (Sum.inl i) rfl]
    split_ifs with h'
    · subst h'
      show X.C₁.logScale i / X.C₁.logScale i ∈ _
      rw [div_self (logScale_ne_zero X.C₁ i)]; exact X.C₁.R.one_mem
    · rw [zero_div]; exact X.C₁.R.zero_mem
  have hDT : ∀ j x (hx : x ∈ T), D j ⟨x, hTLeAdjoin hx⟩ ∈ T := by
    intro j
    refine derivation_mem_of_mem_adjoin_groundValuationRing (D j) T hTLeAdjoin le_rfl ?_
    rintro s (hs | rfl | ⟨i, rfl⟩)
    · exact hC1T _ (hDK j s hs)
    · rw [hDval j _ (Sum.inr 0) (by simp [z])]
      split_ifs
      · exact hnT j
      · exact zero_mem _
    · rw [hDval j _ (Sum.inr i.succ) (by simp [z])]
      split_ifs
      · exact hnT j
      · exact zero_mem _
  have hST : A₁ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert Y.u (Set.range b)) ≤ T := by
    refine sup_le ?_ (Algebra.adjoin_mono Set.subset_union_right)
    intro x hx
    refine hC1T x ?_
    have : x ∈ (X.C₁.R : Set Ω) := by
      rw [hC1]; exact ⟨x, hx, 1, A₁.one_mem, map_one _, (div_one x).symm⟩
    exact this
  have hDA : ∀ j (y : Qb.fieldRange), (y : Ω) ∈ ((A₁ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert Y.u (Set.range b))).comap
      ((adjoinParams (adjoinParams K ![Y.u]) b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Qb) → D' j y ∈ R₁.R := by
    intro j y hy
    obtain ⟨g, hg, hgy⟩ := Subalgebra.mem_map.1 hy
    have hgS : (g : Ω) ∈ T := hST ((Subalgebra.mem_comap _ _ _).1 hg)
    rw [hD', transportDerivation_apply Qb (D j) (hDE j) g y hgy.symm]
    exact hQT _ (hDT j _ hgS)
  choose β hβA hβM hβt using fun l => hDen.2 _ (R₁.coord_mem l)
  have hBent : ∀ j l, β l * R₁.logScale l * (D' j (τ₁ l) / R₁.logScale l) ∈ R₁.R := by
    intro j l
    have hβ0 : β l ≠ 0 := (hβM l).ne_zero
    have hβF : β l ∈ Qb.fieldRange := R₁.mem_field_of_mem_ring (hDen.1 (hβA l))
    have htβF : R₁.coord l * β l ∈ Qb.fieldRange := R₁.mem_field_of_mem_ring (hDen.1 (hβt l))
    have hq : τ₁ l = (⟨R₁.coord l * β l, htβF⟩ : Qb.fieldRange) / ⟨β l, hβF⟩ := by
      apply Subtype.ext
      show R₁.coord l = R₁.coord l * β l / β l
      field_simp
    have e1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.PartialDerivations.derivation_div (D' j) ⟨R₁.coord l * β l, htβF⟩ ⟨β l, hβF⟩ hβ0
    rw [← hq] at e1
    have hτv : ((τ₁ l : Qb.fieldRange) : Ω) = R₁.coord l := rfl
    have hnu0 := logScale_ne_zero R₁ l
    have : β l * R₁.logScale l * (D' j (τ₁ l) / R₁.logScale l) =
        D' j ⟨R₁.coord l * β l, htβF⟩ - R₁.coord l * D' j ⟨β l, hβF⟩ := by
      rw [e1, hτv]; field_simp
    rw [this]
    exact sub_mem (hDA j _ (hβt l)) (mul_mem (R₁.coord_mem l) (hDA j _ (hβA l)))
  have hNβ : (∏ j, β (e j) * R₁.logScale (e j)) * Nm.det ∈ R₁.R := by
    rw [← Matrix.det_mul_row]
    exact Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogJacobians.det_mem_subalgebra _ _ fun i j => hBent i (e j)
  have hβprod : R₁.IsMonomial (∏ j, β (e j) * R₁.logScale (e j)) :=
    ValuationChart.IsMonomial.prod _ fun j _ => (hβM _).mul (isMonomial_logScale R₁ _)
  have hMmem : M.det ∈ R₁.R := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogJacobians.det_mem_subalgebra _ _ fun i j => hA i (e j)
  have hMono : R₁.IsMonomial (M.det * ((∏ j, β (e j) * R₁.logScale (e j)) * Nm.det)) := by
    rw [mul_left_comm, hdet, mul_one]; exact hβprod
  exact ⟨hMmem, hDiv Qb.fieldRange R₁ _ _ hMmem hNβ hMono⟩

end DerivationTransport
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
