import Desingularization.ReductionOrder.QuotientBasisCoordinates
import Desingularization.LogResolution.ContractionFlows.RadicialFibrations
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineTaylorExpansion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {S : Type*} [CommRing S] {j : ℕ}

noncomputable def axisRestrictionRingHom (i : Fin j) : MvPowerSeries (Fin j) S →+* PowerSeries S where
  toFun F := PowerSeries.mk fun n => coeff (Finsupp.single i n) F
  map_one' := by
    ext n
    simp only [PowerSeries.coeff_mk, coeff_one, PowerSeries.coeff_one, Finsupp.single_eq_zero]
  map_mul' F G := by
    ext n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk, coeff_mul, Finsupp.antidiagonal_single,
      Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [PowerSeries.coeff_mk]
  map_zero' := by ext n; simp
  map_add' F G := by ext n; simp

lemma coeff_axisRestrictionRingHom (i : Fin j) (F : MvPowerSeries (Fin j) S) (n : ℕ) :
    PowerSeries.coeff n (axisRestrictionRingHom i F) = coeff (Finsupp.single i n) F := by
  simp [axisRestrictionRingHom]

end

section
variable {S : Type*} [CommRing S]

noncomputable abbrev idealSpanXPow (q : ℕ) : Ideal (PowerSeries S) := Ideal.span {PowerSeries.X ^ q}

lemma quotient_mk_idealSpanXPow_eq_zero_iff {q : ℕ} (φ : PowerSeries S) :
    Ideal.Quotient.mk (idealSpanXPow q) φ = 0 ↔ ∀ n < q, PowerSeries.coeff n φ = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]

lemma quotient_mk_idealSpanXPow_eq_iff {q : ℕ} (φ ψ : PowerSeries S) :
    Ideal.Quotient.mk (idealSpanXPow q) φ = Ideal.Quotient.mk (idealSpanXPow q) ψ ↔
      ∀ n < q, PowerSeries.coeff n φ = PowerSeries.coeff n ψ := by
  rw [← sub_eq_zero, ← map_sub, quotient_mk_idealSpanXPow_eq_zero_iff]
  simp only [map_sub, sub_eq_zero]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j d : ℕ}
variable {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma eq_zero_of_sum_subst_mul_eq_zero (hQ : Desingularization.NilpotentDerivations.OrderIdeals.IsQuotientBasis w bas) {c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i))
    (h : ∑ i, subst w (c i) * bas i = 0) : c = 0 := by
  funext i
  have := hQ.hiso c hc i
  rw [h, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at this
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hc i) (le_antisymm this (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _))

lemma eq_of_sum_subst_mul_eq (hQ : Desingularization.NilpotentDerivations.OrderIdeals.IsQuotientBasis w bas) {c c' : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i))
    (hc' : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c' i)) (h : ∑ i, subst w (c i) * bas i = ∑ i, subst w (c' i) * bas i) :
    c = c' := by
  have hs := Desingularization.NilpotentDerivations.OrderIdeals.hasSubst_of_constantCoeff_eq_zero (fun m => (hQ.hw m).2)
  have e := eq_zero_of_sum_subst_mul_eq_zero hQ (c := c - c') (fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hc i) (hc' i)) (by
    simp only [Pi.sub_apply, ← MvPowerSeries.substAlgHom_apply hs, map_sub, sub_mul, Finset.sum_sub_distrib]
    simp only [MvPowerSeries.substAlgHom_apply hs]
    rw [h, sub_self])
  funext i
  exact sub_eq_zero.1 (congrFun e i)

noncomputable def substRingHom (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hw : ∀ m, constantCoeff (w m) = 0) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  (MvPowerSeries.substAlgHom (Desingularization.NilpotentDerivations.OrderIdeals.hasSubst_of_constantCoeff_eq_zero hw)).toRingHom

lemma substRingHom_apply (hw : ∀ m, constantCoeff (w m) = 0) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : substRingHom w hw g = subst w g := by
  simp [substRingHom, MvPowerSeries.substAlgHom_apply]

def CoeffIsBounded (φ : PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : Prop := ∀ n, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.coeff n φ)

lemma coeffIsBounded_sub {φ ψ : PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (h1 : CoeffIsBounded φ) (h2 : CoeffIsBounded ψ) : CoeffIsBounded (φ - ψ) :=
  fun n => by rw [map_sub]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (h1 n) (h2 n)

lemma coeffIsBounded_mul {φ ψ : PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (h1 : CoeffIsBounded φ) (h2 : CoeffIsBounded ψ) : CoeffIsBounded (φ * ψ) :=
  fun n => by
    rw [PowerSeries.coeff_mul]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun x _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (h1 _) (h2 _)

lemma coeffIsBounded_C {a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ha : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs a) : CoeffIsBounded (PowerSeries.C a) :=
  fun n => by rw [PowerSeries.coeff_C]; split_ifs; exacts [ha, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero]

lemma coeffIsBounded_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (h : ∀ i ∈ s, CoeffIsBounded (f i)) :
    CoeffIsBounded (∑ i ∈ s, f i) := fun n => by
  rw [map_sum]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i hi => h i hi n

lemma quotient_mk_eq_zero_of_sum_map_mul_eq_zero (hQ : Desingularization.NilpotentDerivations.OrderIdeals.IsQuotientBasis w bas) (q : ℕ) (z : Fin d → PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hz : ∀ r, CoeffIsBounded (z r))
    (h : ∑ r, Ideal.Quotient.mk (idealSpanXPow q) (PowerSeries.map (substRingHom w fun m => (hQ.hw m).2) (z r)) *
      Ideal.Quotient.mk (idealSpanXPow q) (PowerSeries.C (bas r)) = 0) :
    ∀ r, Ideal.Quotient.mk (idealSpanXPow q) (z r) = 0 := by
  simp only [← map_mul] at h
  rw [← map_sum, quotient_mk_idealSpanXPow_eq_zero_iff] at h
  simp only [map_sum, PowerSeries.coeff_mul_C, PowerSeries.coeff_map, substRingHom_apply] at h
  intro r
  rw [quotient_mk_idealSpanXPow_eq_zero_iff]
  intro n hn
  exact congrFun (eq_zero_of_sum_subst_mul_eq_zero hQ (c := fun r => PowerSeries.coeff n (z r)) (fun r => hz r n) (h n hn)) r

end

section
variable {R' A : Type*} [CommRing R'] [CommRing A] {d : ℕ}

lemma sum_map_mul_sum_eq_sum_map_matrix_mul (ω : R' →+* A) (X Y : Matrix (Fin d) (Fin d) R') (γ : Fin d → A) (t : Fin d) :
    ∑ s, ω (Y s t) * ∑ r, ω (X r s) * γ r = ∑ r, ω ((X * Y) r t) * γ r := by
  simp only [Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j d : ℕ}
variable {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

noncomputable def taylorBasisCoordMatrix (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) :
    Matrix (Fin d) (Fin d) (PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :=
  Matrix.of fun s t => PowerSeries.mk fun n => Desingularization.NilpotentDerivations.OrderIdeals.coordinates w bas (coeff (Finsupp.single i n) (T (bas t))) s

variable {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {i : Fin j}

lemma coeffIsBounded_taylorBasisCoordMatrix (hQ : Desingularization.NilpotentDerivations.OrderIdeals.IsQuotientBasis w bas) (hTb : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f))) (s t : Fin d) :
    CoeffIsBounded (taylorBasisCoordMatrix w bas T i s t) := fun n => by
  simp only [taylorBasisCoordMatrix, Matrix.of_apply, PowerSeries.coeff_mk]
  exact (Desingularization.NilpotentDerivations.OrderIdeals.isCoordinates_coordinates hQ (hTb _ (Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_of_hasIntegralCoeffs (hQ.hbas t)) _)).1 s

lemma axisRestrictionRingHom_apply_basis (hQ : Desingularization.NilpotentDerivations.OrderIdeals.IsQuotientBasis w bas) (hTb : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f))) (t : Fin d) :
    axisRestrictionRingHom i (T (bas t)) = ∑ s, PowerSeries.map (substRingHom w fun m => (hQ.hw m).2) (taylorBasisCoordMatrix w bas T i s t) *
      PowerSeries.C (bas s) := by
  refine PowerSeries.ext fun n => ?_
  simp only [map_sum, PowerSeries.coeff_mul_C, PowerSeries.coeff_map, substRingHom_apply, coeff_axisRestrictionRingHom, taylorBasisCoordMatrix,
    Matrix.of_apply, PowerSeries.coeff_mk]
  exact (Desingularization.NilpotentDerivations.OrderIdeals.isCoordinates_coordinates hQ (hTb _ (Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_of_hasIntegralCoeffs (hQ.hbas t)) _)).2

lemma coordinates_basis (hQ : Desingularization.NilpotentDerivations.OrderIdeals.IsQuotientBasis w bas) (t : Fin d) : Desingularization.NilpotentDerivations.OrderIdeals.coordinates w bas (bas t) = Pi.single t 1 := by
  have hw : ∀ m, constantCoeff (w m) = 0 := fun m => (hQ.hw m).2
  have hb := Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_of_hasIntegralCoeffs (hQ.hbas t)
  refine eq_of_sum_subst_mul_eq hQ (Desingularization.NilpotentDerivations.OrderIdeals.isCoordinates_coordinates hQ hb).1 (fun s => ?_) ?_
  · rw [Pi.single_apply]; split_ifs; exacts [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero]
  · rw [← (Desingularization.NilpotentDerivations.OrderIdeals.isCoordinates_coordinates hQ hb).2]
    rw [Finset.sum_eq_single t (fun b _ hb => by rw [Pi.single_eq_of_ne hb, ← substRingHom_apply hw, map_zero,
      zero_mul]) (by simp), Pi.single_eq_same, ← substRingHom_apply hw, map_one, one_mul]

lemma isUnit_det_taylorBasisCoordMatrix (hQ : Desingularization.NilpotentDerivations.OrderIdeals.IsQuotientBasis w bas) (hT0 : ∀ f, constantCoeff (T f) = f) :
    IsUnit (taylorBasisCoordMatrix w bas T i).det := by
  rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
  have : (PowerSeries.constantCoeff (R := Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).mapMatrix (taylorBasisCoordMatrix w bas T i) = 1 := by
    refine Matrix.ext fun s t => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, taylorBasisCoordMatrix, Matrix.of_apply,
      PowerSeries.constantCoeff_mk, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, hT0,
      coordinates_basis hQ, Pi.single_apply, Matrix.one_apply]
  rw [this, Matrix.det_one]
  exact isUnit_one

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j d : ℕ}

theorem isKilledByHasseDerivatives_subst_relNorm {p : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NilpotentDerivations.OrderIdeals.IsQuotientBasis w bas)
    {T T' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (i : Fin j)
    (hT0 : ∀ f, constantCoeff (T f) = f)
    (hTb : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f)))
    (hT'b : ∀ g, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T' g)))
    (hcomp : ∀ g K, coeff K (T (subst w g)) = subst w (coeff K (T' g)))
    {N : ℕ} {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hk : Desingularization.LogResolution.ArtinSchreierFlows.IsKilledByHasseDerivatives T i (p ^ N) f) :
    Desingularization.LogResolution.ArtinSchreierFlows.IsKilledByHasseDerivatives T i (p ^ N) (subst w (Desingularization.NilpotentDerivations.OrderIdeals.relNorm w bas f)) := by
  have hw : ∀ m, constantCoeff (w m) = 0 := fun m => (hQ.hw m).2
  let π := Ideal.Quotient.mk (idealSpanXPow (S := Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (p ^ N))
  let ω : PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) →+* _ := π.comp (PowerSeries.map (substRingHom w hw))
  let γ : Fin d → _ := fun r => π (PowerSeries.C (bas r))
  let M := Desingularization.NilpotentDerivations.OrderIdeals.mulMatrix w bas f
  let B := taylorBasisCoordMatrix w bas T i
  let Mc := M.map PowerSeries.C
  let ψ' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (axisRestrictionRingHom i).comp T'.toRingHom
  let M' := M.map ψ'
  have hbas : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (bas s) := fun s => Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_of_hasIntegralCoeffs (hQ.hbas s)
  have hMd : ∀ t, (∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (M s t)) ∧ f * bas t = ∑ s, subst w (M s t) * bas s :=
    fun t => Desingularization.NilpotentDerivations.OrderIdeals.isCoordinates_coordinates hQ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hf (hbas t))
  have hcomp' : ∀ g, axisRestrictionRingHom i (T (subst w g)) = PowerSeries.map (substRingHom w hw) (axisRestrictionRingHom i (T' g)) :=
    fun g => PowerSeries.ext fun n => by
      rw [coeff_axisRestrictionRingHom, PowerSeries.coeff_map, coeff_axisRestrictionRingHom, hcomp, substRingHom_apply]
  have E1 : π (axisRestrictionRingHom i (T f)) = π (PowerSeries.C f) := by
    rw [quotient_mk_idealSpanXPow_eq_iff]
    intro n hn
    rw [coeff_axisRestrictionRingHom, PowerSeries.coeff_C]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [if_pos rfl, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, hT0]
    · rw [if_neg hn0.ne', hk n hn0 hn]
  have hβ : ∀ t, π (axisRestrictionRingHom i (T (bas t))) = ∑ s, ω (B s t) * γ s := fun t => by
    rw [axisRestrictionRingHom_apply_basis hQ hTb t, map_sum]
    simp only [map_mul]
    rfl
  have E2 : ∀ s, π (PowerSeries.C f) * γ s = ∑ r, ω (Mc r s) * γ r := fun s => by
    show π (PowerSeries.C f) * π (PowerSeries.C (bas s)) =
      ∑ r, π (PowerSeries.map (substRingHom w hw) (PowerSeries.C (M r s))) * π (PowerSeries.C (bas r))
    rw [← map_mul, ← map_mul, (hMd s).2, map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_mul, PowerSeries.map_C, substRingHom_apply]
  have E3 : ∀ t, axisRestrictionRingHom i (T (f * bas t)) =
      ∑ s, PowerSeries.map (substRingHom w hw) (M' s t) * axisRestrictionRingHom i (T (bas s)) := fun t => by
    rw [(hMd t).2, map_sum, map_sum]
    simp only [map_mul, hcomp']
    rfl
  have hcol : ∀ t, ∑ r, ω ((Mc * B) r t) * γ r = ∑ r, ω ((B * M') r t) * γ r := fun t => by
    rw [← sum_map_mul_sum_eq_sum_map_matrix_mul, ← sum_map_mul_sum_eq_sum_map_matrix_mul]
    have h1 : π (axisRestrictionRingHom i (T (f * bas t))) = π (PowerSeries.C f) * π (axisRestrictionRingHom i (T (bas t))) := by
      rw [map_mul, map_mul, map_mul, E1]
    calc ∑ s, ω (B s t) * ∑ r, ω (Mc r s) * γ r
        = π (PowerSeries.C f) * π (axisRestrictionRingHom i (T (bas t))) := by
          rw [hβ, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by rw [← E2]; ring
      _ = π (axisRestrictionRingHom i (T (f * bas t))) := h1.symm
      _ = ∑ s, ω (M' s t) * ∑ r, ω (B r s) * γ r := by
          rw [E3, map_sum]
          exact Finset.sum_congr rfl fun s _ => by rw [map_mul, hβ]; rfl
  have hM' : ∀ s t, CoeffIsBounded (M' s t) := fun s t n => by
    show Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.coeff n (axisRestrictionRingHom i (T' (M s t))))
    rw [coeff_axisRestrictionRingHom]
    exact hT'b _ ((hMd t).1 s) _
  have hz : ∀ t r, π ((Mc * B) r t) = π ((B * M') r t) := by
    intro t
    have := quotient_mk_eq_zero_of_sum_map_mul_eq_zero hQ (p ^ N) (fun r => (Mc * B) r t - (B * M') r t)
      (fun r => coeffIsBounded_sub
        (by rw [Matrix.mul_apply]; exact coeffIsBounded_sum _ _ fun s _ =>
          coeffIsBounded_mul (coeffIsBounded_C ((hMd s).1 r)) (coeffIsBounded_taylorBasisCoordMatrix hQ hTb s t))
        (by rw [Matrix.mul_apply]; exact coeffIsBounded_sum _ _ fun s _ =>
          coeffIsBounded_mul (coeffIsBounded_taylorBasisCoordMatrix hQ hTb r s) (hM' s t)))
      (by simp only [map_sub, sub_mul, Finset.sum_sub_distrib]; exact sub_eq_zero.2 (hcol t))
    intro r
    exact sub_eq_zero.1 (by rw [← map_sub]; exact this r)
  have hmat : π.mapMatrix (Mc * B) = π.mapMatrix (B * M') := Matrix.ext fun r t => hz t r
  have hdet := congrArg Matrix.det hmat
  rw [map_mul, map_mul, Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, ← RingHom.map_det,
    ← RingHom.map_det] at hdet
  have hu : IsUnit (π B.det) := (isUnit_det_taylorBasisCoordMatrix hQ hT0).map π
  have hN : π (PowerSeries.C (Desingularization.NilpotentDerivations.OrderIdeals.relNorm w bas f)) = π (axisRestrictionRingHom i (T' (Desingularization.NilpotentDerivations.OrderIdeals.relNorm w bas f))) := by
    have e1 : Mc.det = PowerSeries.C (Desingularization.NilpotentDerivations.OrderIdeals.relNorm w bas f) := by rw [Desingularization.NilpotentDerivations.OrderIdeals.relNorm, RingHom.map_det]; rfl
    have e2 : M'.det = axisRestrictionRingHom i (T' (Desingularization.NilpotentDerivations.OrderIdeals.relNorm w bas f)) := by
      rw [Desingularization.NilpotentDerivations.OrderIdeals.relNorm, show axisRestrictionRingHom i (T' (Desingularization.NilpotentDerivations.OrderIdeals.mulMatrix w bas f).det) = ψ' (Desingularization.NilpotentDerivations.OrderIdeals.mulMatrix w bas f).det from rfl, RingHom.map_det]
      rfl
    rw [← e1, ← e2]
    rw [mul_comm (π B.det)] at hdet
    exact hu.mul_right_cancel hdet
  rw [quotient_mk_idealSpanXPow_eq_iff] at hN
  intro n hn0 hnq
  rw [← coeff_axisRestrictionRingHom, hcomp', PowerSeries.coeff_map, ← hN n hnq, PowerSeries.coeff_C, if_neg hn0.ne',
    map_zero]

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineTaylorExpansion
