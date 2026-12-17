import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.LocalFraction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.ChartCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.LocalFraction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DifferentialFractionRepresentation

universe u
section
variable {Λ K KY : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field KY] [Algebra Λ KY]
  [FaithfulSMul Λ KY]
variable {A : Subalgebra Λ K} {q : Ideal A} {B : Subalgebra Λ A}

theorem isLocalFraction_of_mem_localizationAt_projectiveChart (hq : q.IsPrime) {η : Subalgebra Λ KY} (ρ : η →ₐ[Λ] K) {M : ℕ} (s : Fin (M + 1) → KY)
    (hs : ∀ i, s i ≠ 0) (b a : Fin (M + 1)) (yb : Fin (M + 1) → η) (hyb : ∀ i, (yb i : KY) = s i / s b)
    (hgood : ∀ i, IsLocalFraction q B (ρ (yb i)) ∧ ρ (yb i) ∈ localizationAt A q)
    (P : Ideal (projectiveChart (k := Λ) s a)) (hP : P.IsPrime) (hη : localizationAt (projectiveChart (k := Λ) s a) P ≤ η)
    (hρR : ∀ x : η, (x : KY) ∈ localizationAt (projectiveChart (k := Λ) s a) P → ρ x ∈ localizationAt A q) :
    ∀ x : η, (x : KY) ∈ localizationAt (projectiveChart (k := Λ) s a) P → IsLocalFraction q B (ρ x) := by
  set RY := localizationAt (projectiveChart (k := Λ) s a) P with hRY
  have hCη : projectiveChart (k := Λ) s a ≤ η := (projectiveChart_le_localizationAt s a P).trans hη
  have hmemC : ∀ i, s i / s a ∈ projectiveChart (k := Λ) s a := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have hwRY : s b / s a ∈ RY := projectiveChart_le_localizationAt s a P (hmemC b)
  set w : η := ⟨s b / s a, hη hwRY⟩ with hw
  have hw1 : yb a * w = 1 := Subtype.ext (by
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one, hyb, hw]
    field_simp [hs a, hs b])
  have hρw1 : ρ (yb a) * ρ w = 1 := by rw [← map_mul, hw1, map_one]
  have hρa0 : ρ (yb a) ≠ 0 := left_ne_zero_of_mul_eq_one hρw1
  have hρw : ρ w = (ρ (yb a))⁻¹ := eq_inv_of_mul_eq_one_right hρw1
  have hGw : IsLocalFraction q B (ρ w) := by
    rw [hρw]
    exact isLocalFraction_inv hq (hgood a).1 hρa0 (hgood a).2 (hρw ▸ hρR w hwRY)
  have hgen : ∀ i (h : s i / s a ∈ η), IsLocalFraction q B (ρ ⟨s i / s a, h⟩) := by
    intro i h
    have e : (⟨s i / s a, h⟩ : η) = yb i * w := Subtype.ext (by
      simp only [Subalgebra.coe_mul, hyb, hw]
      field_simp [hs a, hs b])
    rw [e, map_mul]
    exact isLocalFraction_mul hq (hgood i).1 hGw
  have hC : ∀ c ∈ projectiveChart (k := Λ) s a, ∀ h : c ∈ η, IsLocalFraction q B (ρ ⟨c, h⟩) := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hgen i
    | algebraMap r =>
      intro h
      have : (⟨algebraMap Λ KY r, h⟩ : η) = algebraMap Λ η r := rfl
      rw [this, AlgHom.commutes]; exact isLocalFraction_algebraMap hq r
    | add x y hx hy ihx ihy =>
      intro h
      have : (⟨x + y, h⟩ : η) = ⟨x, hCη hx⟩ + ⟨y, hCη hy⟩ := rfl
      rw [this, map_add]; exact isLocalFraction_add hq (ihx _) (ihy _)
    | mul x y hx hy ihx ihy =>
      intro h
      have : (⟨x * y, h⟩ : η) = ⟨x, hCη hx⟩ * ⟨y, hCη hy⟩ := rfl
      rw [this, map_mul]; exact isLocalFraction_mul hq (ihx _) (ihy _)
  intro x hx
  obtain ⟨c, e, he, hxe⟩ := (MonomialHull.mem_localizationAt_iff hP).1 hx
  have heU : IsUnitIn RY (e : KY) := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hP e).2 he
  have hcη : (c : KY) ∈ η := hCη c.2
  have heη : (e : KY) ∈ η := hCη e.2
  have heiη : (e : KY)⁻¹ ∈ η := hη heU.2.2
  have hx' : x = ⟨c, hcη⟩ * ⟨(e : KY)⁻¹, heiη⟩ := Subtype.ext (by
    simp only [Subalgebra.coe_mul]; rw [hxe, div_eq_mul_inv])
  have hee : (⟨e, heη⟩ : η) * ⟨(e : KY)⁻¹, heiη⟩ = 1 := Subtype.ext (by
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one]; exact mul_inv_cancel₀ heU.2.1)
  have hρee : ρ ⟨e, heη⟩ * ρ ⟨(e : KY)⁻¹, heiη⟩ = 1 := by rw [← map_mul, hee, map_one]
  have hρe0 : ρ ⟨e, heη⟩ ≠ 0 := left_ne_zero_of_mul_eq_one hρee
  have hρei : ρ ⟨(e : KY)⁻¹, heiη⟩ = (ρ ⟨e, heη⟩)⁻¹ := eq_inv_of_mul_eq_one_right hρee
  rw [hx', map_mul, hρei]
  refine isLocalFraction_mul hq (hC c c.2 hcη) (isLocalFraction_inv hq (hC e e.2 heη) hρe0 (hρR _ heU.1) ?_)
  rw [← hρei]; exact hρR _ heU.2.2

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.LocalFraction

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.LocalFraction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DifferentialFractionRepresentation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift

universe u
section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem localFractionOfCoordinateImage : LocalFractionOfCoordinateImage Λ p κ red s t φ := by
  intro _hB S c fd XT j H ym xm C hst b yb hyb ch hY hT z q hq hg
  set B := (coordinateEvalHom Λ p t ym b yb ch.A hY hT).range with hBdef
  obtain ⟨-, -, -, -, -, -, hTπ, -⟩ := hst
  set R := localizationAt ch.A q with hRdef
  have hRspec : R ∈ spec ch.A := ⟨q, hq, rfl⟩
  have hRX : R ∈ H.F.X := ch.sub hRspec
  have hAR : ∀ a : ch.A, (a : H.K) ∈ R := fun a => Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DifferentialFractionRepresentation.le_localizationAt q a.2
  have hπ : (1 : H.K) ∈ H.F.π R := by
    rw [ch.pi R hRspec]
    have hU := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hq _).2 hg
    refine Submodule.mem_span_singleton.2 ⟨⟨_, hU.2.2⟩, ?_⟩
    show _ * _ = (1 : H.K)
    exact inv_mul_cancel₀ hU.2.1
  have hTinv : ∀ l, (ym.T l)⁻¹ ∈ R := by
    intro l
    obtain ⟨-, hsp⟩ := hTπ R hRX l
    rw [hsp] at hπ
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hπ
    have ha' : (a : H.K) * ym.T l ^ S.radiusExponent = 1 := ha
    have hr : S.radiusExponent = (S.radiusExponent - 1) + 1 := by unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.radiusExponent; omega
    have e : (a : H.K) * ym.T l ^ (S.radiusExponent - 1) = (ym.T l)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [mul_assoc, ← pow_succ, ← hr, ha']
    rw [← e]; exact mul_mem a.2 (pow_mem (hTπ R hRX l).1 _)
  obtain ⟨RY, hRYY, hRYη, hloc⟩ := ym.imm R hRX hπ
  obtain ⟨a, hRYa⟩ := Set.mem_iUnion.1 (S.isOpenInProjectiveSpace.2.1.1 hRYY)
  obtain ⟨P, hP, rfl⟩ := hRYa
  have hYB : ∀ i', IsLocalFraction q B (ym.ρ (yb (b.succAbove i'))) := fun i' => by
    have := isLocalFraction_coe (B := B) hq (z := coordinateEvalHom Λ p t ym b yb ch.A hY hT (MvPolynomial.X (Sum.inl i'))) ⟨_, rfl⟩
    simpa [coordinateEvalHom] using this
  have hCoordIsLocalFraction : ∀ l, IsLocalFraction q B (ym.T l) := fun l => by
    have := isLocalFraction_coe (B := B) hq (z := coordinateEvalHom Λ p t ym b yb ch.A hY hT (MvPolynomial.X (Sum.inr l))) ⟨_, rfl⟩
    simpa [coordinateEvalHom] using this
  have hgood : ∀ i, IsLocalFraction q B (ym.ρ (yb i)) ∧ ym.ρ (yb i) ∈ R := by
    intro i
    refine ⟨?_, hAR ⟨_, hY i⟩⟩
    rcases Fin.eq_self_or_eq_succAbove b i with h | ⟨i', rfl⟩
    · have e1 : yb i = 1 := Subtype.ext (by rw [hyb, Subalgebra.coe_one, h]; exact div_self (S.isOpenInProjectiveSpace.1 b))
      rw [e1, map_one]
      simpa using isLocalFraction_coe (B := B) hq (z := 1) B.one_mem
    · exact hYB i'
  have hρR : ∀ x : ym.η, (x : S.KY) ∈ localizationAt (projectiveChart (k := Λ) S.s a) P → ym.ρ x ∈ R :=
    fun x hx => hloc.1 (Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, hx, rfl⟩)))
  have hamb := isLocalFraction_of_mem_localizationAt_projectiveChart (B := B) hq ym.ρ S.s S.isOpenInProjectiveSpace.1 b a yb hyb hgood P hP hRYη hρR
  refine exists_mul_mem_of_isLocalizationOf hq hloc (fun r hr => isLocalFraction_of_mem_adjoin hq ?_ hr) z
  rintro r ((⟨x, hx, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩)
  · exact hamb x hx
  · exact hCoordIsLocalFraction l
  · exact isLocalFraction_inv hq (hCoordIsLocalFraction l) (ym.Tne l) (hTπ R hRX l).1 (hTinv l)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.LocalFraction
