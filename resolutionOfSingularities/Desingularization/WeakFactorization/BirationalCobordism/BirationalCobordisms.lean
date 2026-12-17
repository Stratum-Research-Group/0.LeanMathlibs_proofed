import Desingularization.WeakFactorization.ChamberChain.ChamberChains
import Desingularization.WeakFactorization.Wall.GradedExtensionsAndWalls
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
import Desingularization.SemistableReduction.SeriesFamilies.MuGradingWall
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def LiesOver (i : K →ₐ[k] L) (R' : Subalgebra k L) (R : Subalgebra k K) : Prop := _root_.Desingularization.LogRegularModels.Dominates R' (R.map i)

def productWithProjectiveLine (i : K →ₐ[k] L) (z : L) (Y : _root_.Desingularization.LogRegularModels.Model k K) : _root_.Desingularization.LogRegularModels.Model k L :=
  {R' | ∃ R ∈ Y, (R' ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k ((R.map i : Set L) ∪ {z})) ∨
    R' ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k ((R.map i : Set L) ∪ {z⁻¹}))) ∧ LiesOver i R' R}

def homogeneousGenerators (i : K →ₐ[k] L) (z : L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (S : Set ℕ) (s : ℤ)
    (R' : Subalgebra k L) : Set L :=
  {f | ∃ a ∈ S, ∃ R ∈ Y, LiesOver i R' R ∧ ∃ g ∈ E a R, f = i g * z ^ (s * a)}

def gradedIdeal (i : K →ₐ[k] L) (z : L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) : _root_.Desingularization.LogRegularModels.IdealSheaf k L := fun R' =>
  {f | (z ∈ R' ∧ f ∈ _root_.Desingularization.LogRegularModels.spanIn R' (homogeneousGenerators i z Y J0 Set.univ 1 R')) ∨
    (z ∉ R' ∧ f ∈ _root_.Desingularization.LogRegularModels.spanIn R' (homogeneousGenerators i z Y Jinf Set.univ (-1) R'))}

def cobordismIdeals (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K := fun a => if a = 0 then I else Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal

def blowupOfProduct (i : K →ₐ[k] L) (z : L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : _root_.Desingularization.LogRegularModels.Model k L :=
  _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine i z Y) (gradedIdeal i z Y (cobordismIdeals I) (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal))

def MemLocalRings (i : K →ₐ[k] L) (z : L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R' : Subalgebra k L) : Prop :=
  z⁻¹ ∈ R' ∨ ∃ R ∈ Y, LiesOver i R' R ∧ ∃ g ∈ I R, g ≠ 0 ∧ z / i g ∈ R' ∧ ∀ f ∈ I R, i f / i g ∈ R'

def interpolatedIdeals (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ) : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K := fun a R => J0 a R ∩ Jinf (n - a) R

def extendedIdeal (i : K →ₐ[k] L) (z : L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ) : _root_.Desingularization.LogRegularModels.IdealSheaf k L :=
  fun R' => _root_.Desingularization.LogRegularModels.spanIn R' (homogeneousGenerators i z Y E {a | a ≤ n} 1 R')

def weightSet (i : K →ₐ[k] L) (z : L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ) (R' : Subalgebra k L) : Set ℕ :=
  {a | a ≤ n ∧ ∃ R ∈ Y, LiesOver i R' R ∧ ∃ g ∈ E a R, g ≠ 0 ∧ extendedIdeal i z Y E n R' = _root_.Desingularization.LogRegularModels.spanIn R' {i g * z ^ a}}

def weightSliceSpace (i : K →ₐ[k] L) (z : L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ) (B : _root_.Desingularization.LogRegularModels.Model k L) (a : ℚ) :
    _root_.Desingularization.LogRegularModels.Model k L :=
  {R' | R' ∈ B ∧ ∃ a₁ ∈ weightSet i z Y E n R', ∃ a₂ ∈ weightSet i z Y E n R', (a₁ : ℚ) ≤ a ∧ a ≤ a₂}

def coefficientPower (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n d e : ℕ) : _root_.Desingularization.LogRegularModels.IdealSheaf k K := fun R =>
  _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ a : Fin d → ℕ, (∀ l, a l ≤ n) ∧ ∑ l, a l = e ∧
    ∃ g : Fin d → K, (∀ l, g l ∈ E (a l) R) ∧ f = ∏ l, g l}

def weightedQuotient (Y : _root_.Desingularization.LogRegularModels.Model k K) (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n d e : ℕ) : _root_.Desingularization.LogRegularModels.Model k K := _root_.Desingularization.LogRegularModels.normalizedBlowup Y (coefficientPower E n d e)

end

variable (k : Type u) [Field k]

def CobordismFieldExists : Prop := ∀ (K : Type u) [Field K] [Algebra k K],
  ∃ (L : Type u) (_ : Field L) (_ : Algebra k L), Nonempty (GradedExtension k K L)

structure CobordismConditions {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
    (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L) : Prop where
  is_variety : _root_.Desingularization.LogRegularModels.IsNormalVariety Y
  reg : IsRegularSpace Y
  is_ideal : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I
  regX : IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup Y I)
  ideal_at_zero : ∀ a, _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y (J0 a)
  ideal_at_infinity : ∀ b, _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y (Jinf b)
  monomial_at_zero : ∀ a, ∀ R ∈ Y, J0 a R ⊆ J0 (a + 1) R
  monomial_at_infinity : ∀ b, ∀ R ∈ Y, Jinf b R ⊆ Jinf (b + 1) R
  generates_at_zero : ∀ a, a₀ ≤ a → ∀ R ∈ Y, J0 a R = J0 a₀ R
  generates_at_infinity : ∀ b, b₀ ≤ b → ∀ R ∈ Y, Jinf b R = Jinf b₀ R
  same_field : ∀ R ∈ Y, J0 a₀ R = Jinf b₀ R
  cosupport : ∃ N : ℕ, ∀ R ∈ Y, Desingularization.SemistableReduction.BallPresentations.powIdeal I N R ⊆ J0 0 R ∧ Desingularization.SemistableReduction.BallPresentations.powIdeal I N R ⊆ Jinf 0 R
  is_variety_blowup : _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf))
  invB : F.grading.IsCoveredByInvariantCharts (_root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf))
  regB : IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf))
  is_ideal_divisor : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf)) D
  invertible_divisor : F.grading.IsInvariantIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf)) D
  snc : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf), _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings D R'
  bad_locus : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf), (1 : L) ∈ D R' ↔ MemLocalRings F.embedding F.gradingElement Y I R'
  preserves : ∀ R' ∈ blowupOfProduct F.embedding F.gradingElement Y I, MemLocalRings F.embedding F.gradingElement Y I R' → R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf)
  preserves' : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf), MemLocalRings F.embedding F.gradingElement Y I R' → R' ∈ blowupOfProduct F.embedding F.gradingElement Y I
  dominates : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf), ∃ R₁ ∈ blowupOfProduct F.embedding F.gradingElement Y I, _root_.Desingularization.LogRegularModels.Dominates R' R₁

def CobordismExists : Prop := ∀ [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (K L : Type u) [Field K] [Algebra k K]
  [Field L] [Algebra k L] (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  _root_.Desingularization.LogRegularModels.IsNormalVariety Y → IsRegularSpace Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup Y I) →
  ∃ (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L), CobordismConditions k F Y I a₀ b₀ J0 Jinf D

section
variable {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
  (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L)

abbrev quotientAtWeight : ℚ → _root_.Desingularization.LogRegularModels.Model k L :=
  weightSliceSpace F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) (_root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf))

def ChambersOfCobordism : Prop := CobordismConditions k F Y I a₀ b₀ J0 Jinf D → ∀ i : ℕ, i < a₀ + b₀ + 1 →
  ∃ C : Chamber F, C.base = quotientAtWeight k F Y a₀ b₀ J0 Jinf (i + 1 / 2) ∧ C.boundary = D ∧ IsModel Y I C.space ∧
    (∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d e : ℕ, d₀ ∣ d → 0 < d → (e : ℚ) = (i + 1 / 2) * d →
      C.space = weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e) ∧
    (i = 0 → C.space = _root_.Desingularization.LogRegularModels.normalizedBlowup Y I ∧ ∀ R ∈ C.base, (1 : L) ∈ D R) ∧
    (i + 1 = a₀ + b₀ + 1 → C.space = Y ∧ ∀ R ∈ C.base, (1 : L) ∈ D R)

def WallCrossing : Prop := CobordismConditions k F Y I a₀ b₀ J0 Jinf D → ∀ a : ℕ, 1 ≤ a → a < a₀ + b₀ + 1 → ∀ Cm Cp : Chamber F,
  Cm.base = quotientAtWeight k F Y a₀ b₀ J0 Jinf (a - 1 / 2) → Cp.base = quotientAtWeight k F Y a₀ b₀ J0 Jinf (a + 1 / 2) → Cm.boundary = D → Cp.boundary = D →
  IsModel Y I Cm.space → IsModel Y I Cp.space →
  (∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d e : ℕ, d₀ ∣ d → 0 < d → (e : ℚ) = (a - 1 / 2) * d →
    Cm.space = weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e) →
  (∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d e : ℕ, d₀ ∣ d → 0 < d → (e : ℚ) = (a + 1 / 2) * d →
    Cp.space = weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e) →
  ∃ w : Wall F Y I, w.minus = Cm ∧ w.plus = Cp ∧ w.base = quotientAtWeight k F Y a₀ b₀ J0 Jinf a ∧ w.boundary = D

end

def LinksBetweenChambers : Prop := ∀ [PerfectField k] (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
  (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L),
  ChambersOfCobordism k F Y I a₀ b₀ J0 Jinf D ∧ WallCrossing k F Y I a₀ b₀ J0 Jinf D

def ChamberFactorization : Prop := ∀ [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (K : Type u) [Field K] [Algebra k K]
  (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsNormalVariety Y → IsRegularSpace Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup Y I) →
  ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (F : GradedExtension k K L) (m : ℕ) (c : Fin (m + 1) → Chamber F)
    (w : Fin m → Wall F Y I), (c 0).space = _root_.Desingularization.LogRegularModels.normalizedBlowup Y I ∧ (c (Fin.last m)).space = Y ∧ (∀ j, IsModel Y I (c j).space) ∧
    (∀ R ∈ (c 0).base, (1 : L) ∈ (c 0).boundary R) ∧ (∀ R ∈ (c (Fin.last m)).base, (1 : L) ∈ (c (Fin.last m)).boundary R) ∧
    ∀ j : Fin m, (w j).minus = c j.castSucc ∧ (w j).plus = c j.succ

theorem chamberFactorization_of_cobordism (h0 : CobordismFieldExists k) (hA : CobordismExists k) (hB : LinksBetweenChambers k) :
    ChamberFactorization k := by
  intro _ p _ _ K _ _ Y I hY hreg hI hX
  obtain ⟨L, fL, aL, ⟨F⟩⟩ := h0 K
  obtain ⟨a₀, b₀, J0, Jinf, D, hC⟩ := hA p K L F Y I hY hreg hI hX
  obtain ⟨hch, hwall⟩ := hB K L F Y I a₀ b₀ J0 Jinf D
  have hch' := fun j : Fin (a₀ + b₀ + 1) => hch hC j.val j.isLt
  choose c hbase hbd hmod hw hfirst hlast using hch'
  have hw' : ∀ j : Fin (a₀ + b₀), ∃ w : Wall F Y I, w.minus = c j.castSucc ∧ w.plus = c j.succ := by
    intro j
    have hbm : (c j.castSucc).base =
        quotientAtWeight k F Y a₀ b₀ J0 Jinf (((j.val + 1 : ℕ) : ℚ) - 1 / 2) := by
      rw [hbase, Fin.val_castSucc]
      congr 1
      push_cast
      ring
    have hbp : (c j.succ).base =
        quotientAtWeight k F Y a₀ b₀ J0 Jinf (((j.val + 1 : ℕ) : ℚ) + 1 / 2) := by
      rw [hbase, Fin.val_succ]
    have hdm : ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d e : ℕ, d₀ ∣ d → 0 < d →
        (e : ℚ) = (((j.val + 1 : ℕ) : ℚ) - 1 / 2) * d →
        (c j.castSucc).space = weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e := by
      obtain ⟨d₀, hd₀, h⟩ := hw j.castSucc
      refine ⟨d₀, hd₀, fun d e hd hdpos he => h d e hd hdpos ?_⟩
      rw [he, Fin.val_castSucc]
      push_cast
      ring
    have hdp : ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d e : ℕ, d₀ ∣ d → 0 < d →
        (e : ℚ) = (((j.val + 1 : ℕ) : ℚ) + 1 / 2) * d →
        (c j.succ).space = weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e := by
      obtain ⟨d₀, hd₀, h⟩ := hw j.succ
      refine ⟨d₀, hd₀, fun d e hd hdpos he => h d e hd hdpos ?_⟩
      rw [he, Fin.val_succ]
    obtain ⟨w, h1, h2, -, -⟩ := hwall hC (j.val + 1) (by omega) (by omega) (c j.castSucc) (c j.succ)
      hbm hbp (hbd _) (hbd _) (hmod _) (hmod _) hdm hdp
    exact ⟨w, h1, h2⟩
  choose w hwm hwp using hw'
  have hz : ((0 : Fin (a₀ + b₀ + 1)) : ℕ) = 0 := rfl
  have hl : ((Fin.last (a₀ + b₀) : Fin (a₀ + b₀ + 1)) : ℕ) + 1 = a₀ + b₀ + 1 := by simp
  refine ⟨L, fL, aL, F, a₀ + b₀, c, w, (hfirst 0 hz).1, (hlast _ hl).1, hmod, ?_, ?_,
    fun j => ⟨hwm j, hwp j⟩⟩
  · intro R hR
    rw [hbd]
    exact (hfirst 0 hz).2 R hR
  · intro R hR
    rw [hbd]
    exact (hlast _ hl).2 R hR

end Desingularization.WeakFactorization.BirationalCobordism
