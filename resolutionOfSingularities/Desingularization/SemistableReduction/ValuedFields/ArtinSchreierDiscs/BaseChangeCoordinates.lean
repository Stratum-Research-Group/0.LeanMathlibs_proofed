import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.AdaptedBasis
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ValuationFiberCriteria
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {S : Type*} [CommRing S] {j : ℕ}

noncomputable def coeffBoundLinear (i : Fin j) : MvPowerSeries (Fin j) S →+* PowerSeries S where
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

lemma baseChangeMap_coeff (i : Fin j) (F : MvPowerSeries (Fin j) S) (n : ℕ) :
    PowerSeries.coeff n (coeffBoundLinear i F) = coeff (Finsupp.single i n) F := by
  simp [coeffBoundLinear]

end

section
variable {S : Type*} [CommRing S]

noncomputable abbrev coeffBoundInv (q : ℕ) : Ideal (PowerSeries S) := Ideal.span {PowerSeries.X ^ q}

lemma baseChange_mk_eq_zero {q : ℕ} (φ : PowerSeries S) :
    Ideal.Quotient.mk (coeffBoundInv q) φ = 0 ↔ ∀ n < q, PowerSeries.coeff n φ = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]

lemma baseChange_mk_eq {q : ℕ} (φ ψ : PowerSeries S) :
    Ideal.Quotient.mk (coeffBoundInv q) φ = Ideal.Quotient.mk (coeffBoundInv q) ψ ↔
      ∀ n < q, PowerSeries.coeff n φ = PowerSeries.coeff n ψ := by
  rw [← sub_eq_zero, ← map_sub, baseChange_mk_eq_zero]
  simp only [map_sub, sub_eq_zero]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j d : ℕ}
variable {w : Fin j → series j P} {bas : Fin d → series j P}

lemma baseChange_unique (hQ : AdaptedBasis w bas) {c : Fin d → series j P} (hc : ∀ i, IsBounded (c i))
    (h : ∑ i, subst w (c i) * bas i = 0) : c = 0 := by
  funext i
  have := hQ.hiso c hc i
  rw [h, supNorm_zero] at this
  exact eq_zero_of_supNorm_eq_zero (hc i) (le_antisymm this (supNorm_nonneg _))

lemma baseChange_ext (hQ : AdaptedBasis w bas) {c c' : Fin d → series j P} (hc : ∀ i, IsBounded (c i))
    (hc' : ∀ i, IsBounded (c' i)) (h : ∑ i, subst w (c i) * bas i = ∑ i, subst w (c' i) * bas i) :
    c = c' := by
  have hs := hasSubst_C (fun m => (hQ.hw m).2)
  have e := baseChange_unique hQ (c := c - c') (fun i => hasBoundedCoeffs_sub (hc i) (hc' i)) (by
    simp only [Pi.sub_apply, ← substAlgHom_apply hs, map_sub, sub_mul, Finset.sum_sub_distrib]
    simp only [substAlgHom_apply hs]
    rw [h, sub_self])
  funext i
  exact sub_eq_zero.1 (congrFun e i)

noncomputable def coeffBoundSubst (w : Fin j → series j P) (hw : ∀ m, constantCoeff (w m) = 0) : series j P →+* series j P :=
  (substAlgHom (hasSubst_C hw)).toRingHom

lemma baseChangeSum_apply (hw : ∀ m, constantCoeff (w m) = 0) (g : series j P) : coeffBoundSubst w hw g = subst w g := by
  simp [coeffBoundSubst, substAlgHom_apply]

def coeffBoundComp (φ : PowerSeries (series j P)) : Prop := ∀ n, IsBounded (PowerSeries.coeff n φ)

lemma baseChange_coord_sub {φ ψ : PowerSeries (series j P)} (h1 : coeffBoundComp φ) (h2 : coeffBoundComp ψ) : coeffBoundComp (φ - ψ) :=
  fun n => by rw [map_sub]; exact hasBoundedCoeffs_sub (h1 n) (h2 n)

lemma baseChange_coord_mul {φ ψ : PowerSeries (series j P)} (h1 : coeffBoundComp φ) (h2 : coeffBoundComp ψ) : coeffBoundComp (φ * ψ) :=
  fun n => by
    rw [PowerSeries.coeff_mul]
    exact hasBoundedCoeffs_sum _ _ fun x _ => hasBoundedCoeffs_mul (h1 _) (h2 _)

lemma baseChange_coord_C {a : series j P} (ha : IsBounded a) : coeffBoundComp (PowerSeries.C a) :=
  fun n => by rw [PowerSeries.coeff_C]; split_ifs; exacts [ha, hasBoundedCoeffs_zero]

lemma baseChange_coord_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries (series j P)) (h : ∀ i ∈ s, coeffBoundComp (f i)) :
    coeffBoundComp (∑ i ∈ s, f i) := fun n => by
  rw [map_sum]; exact hasBoundedCoeffs_sum _ _ fun i hi => h i hi n

lemma baseChange_coordVector (hQ : AdaptedBasis w bas) (q : ℕ) (z : Fin d → PowerSeries (series j P)) (hz : ∀ r, coeffBoundComp (z r))
    (h : ∑ r, Ideal.Quotient.mk (coeffBoundInv q) (PowerSeries.map (coeffBoundSubst w fun m => (hQ.hw m).2) (z r)) *
      Ideal.Quotient.mk (coeffBoundInv q) (PowerSeries.C (bas r)) = 0) :
    ∀ r, Ideal.Quotient.mk (coeffBoundInv q) (z r) = 0 := by
  simp only [← map_mul] at h
  rw [← map_sum, baseChange_mk_eq_zero] at h
  simp only [map_sum, PowerSeries.coeff_mul_C, PowerSeries.coeff_map, baseChangeSum_apply] at h
  intro r
  rw [baseChange_mk_eq_zero]
  intro n hn
  exact congrFun (baseChange_unique hQ (c := fun r => PowerSeries.coeff n (z r)) (fun r => hz r n) (h n hn)) r

end

section
variable {R' A : Type*} [CommRing R'] [CommRing A] {d : ℕ}

lemma baseChange_algebraMap (ω : R' →+* A) (X Y : Matrix (Fin d) (Fin d) R') (γ : Fin d → A) (t : Fin d) :
    ∑ s, ω (Y s t) * ∑ r, ω (X r s) * γ r = ∑ r, ω ((X * Y) r t) * γ r := by
  simp only [Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j d : ℕ}
variable {w : Fin j → series j P} {bas : Fin d → series j P}

noncomputable def coeffBound (w : Fin j → series j P) (bas : Fin d → series j P)
    (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j) :
    Matrix (Fin d) (Fin d) (PowerSeries (series j P)) :=
  Matrix.of fun s t => PowerSeries.mk fun n => coordinate w bas (coeff (Finsupp.single i n) (T (bas t))) s

variable {T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)} {i : Fin j}

lemma basis_coord_baseChange (hQ : AdaptedBasis w bas) (hTb : ∀ f, IsBounded f → ∀ K, IsBounded (coeff K (T f))) (s t : Fin d) :
    coeffBoundComp (coeffBound w bas T i s t) := fun n => by
  simp only [coeffBound, Matrix.of_apply, PowerSeries.coeff_mk]
  exact (coord_spec hQ (hTb _ (hasBoundedCoeffs_of_isIntegral (hQ.hbas t)) _)).1 s

lemma baseChange_basis (hQ : AdaptedBasis w bas) (hTb : ∀ f, IsBounded f → ∀ K, IsBounded (coeff K (T f))) (t : Fin d) :
    coeffBoundLinear i (T (bas t)) = ∑ s, PowerSeries.map (coeffBoundSubst w fun m => (hQ.hw m).2) (coeffBound w bas T i s t) *
      PowerSeries.C (bas s) := by
  refine PowerSeries.ext fun n => ?_
  simp only [map_sum, PowerSeries.coeff_mul_C, PowerSeries.coeff_map, baseChangeSum_apply, baseChangeMap_coeff, coeffBound,
    Matrix.of_apply, PowerSeries.coeff_mk]
  exact (coord_spec hQ (hTb _ (hasBoundedCoeffs_of_isIntegral (hQ.hbas t)) _)).2

lemma baseChange_coord_basis (hQ : AdaptedBasis w bas) (t : Fin d) : coordinate w bas (bas t) = Pi.single t 1 := by
  have hw : ∀ m, constantCoeff (w m) = 0 := fun m => (hQ.hw m).2
  have hb := hasBoundedCoeffs_of_isIntegral (hQ.hbas t)
  refine baseChange_ext hQ (coord_spec hQ hb).1 (fun s => ?_) ?_
  · rw [Pi.single_apply]; split_ifs; exacts [hasBoundedCoeffs_one, hasBoundedCoeffs_zero]
  · rw [← (coord_spec hQ hb).2]
    rw [Finset.sum_eq_single t (fun b _ hb => by rw [Pi.single_eq_of_ne hb, ← baseChangeSum_apply hw, map_zero,
      zero_mul]) (by simp), Pi.single_eq_same, ← baseChangeSum_apply hw, map_one, one_mul]

lemma baseChange_basis_unit (hQ : AdaptedBasis w bas) (hT0 : ∀ f, constantCoeff (T f) = f) :
    IsUnit (coeffBound w bas T i).det := by
  rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
  have : (PowerSeries.constantCoeff (R := series j P)).mapMatrix (coeffBound w bas T i) = 1 := by
    refine Matrix.ext fun s t => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, coeffBound, Matrix.of_apply,
      PowerSeries.constantCoeff_mk, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, hT0,
      baseChange_coord_basis hQ, Pi.single_apply, Matrix.one_apply]
  rw [this, Matrix.det_one]
  exact isUnit_one

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j d : ℕ}

theorem norm_eq_zero {p : ℕ} {w : Fin j → series j P} {bas : Fin d → series j P} (hQ : AdaptedBasis w bas)
    {T T' : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)} (i : Fin j)
    (hT0 : ∀ f, constantCoeff (T f) = f)
    (hTb : ∀ f, IsBounded f → ∀ K, IsBounded (coeff K (T f)))
    (hT'b : ∀ g, IsBounded g → ∀ K, IsBounded (coeff K (T' g)))
    (hcomp : ∀ g K, coeff K (T (subst w g)) = subst w (coeff K (T' g)))
    {N : ℕ} {f : series j P} (hf : IsBounded f) (hk : Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Annihilates T i (p ^ N) f) :
    Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Annihilates T i (p ^ N) (subst w (norm w bas f)) := by
  have hw : ∀ m, constantCoeff (w m) = 0 := fun m => (hQ.hw m).2
  let π := Ideal.Quotient.mk (coeffBoundInv (S := series j P) (p ^ N))
  let ω : PowerSeries (series j P) →+* _ := π.comp (PowerSeries.map (coeffBoundSubst w hw))
  let γ : Fin d → _ := fun r => π (PowerSeries.C (bas r))
  let M := majorantFunction w bas f
  let B := coeffBound w bas T i
  let Mc := M.map PowerSeries.C
  let ψ' : series j P →+* PowerSeries (series j P) := (coeffBoundLinear i).comp T'.toRingHom
  let M' := M.map ψ'
  have hbas : ∀ s, IsBounded (bas s) := fun s => hasBoundedCoeffs_of_isIntegral (hQ.hbas s)
  have hMd : ∀ t, (∀ s, IsBounded (M s t)) ∧ f * bas t = ∑ s, subst w (M s t) * bas s :=
    fun t => coord_spec hQ (hasBoundedCoeffs_mul hf (hbas t))
  have hcomp' : ∀ g, coeffBoundLinear i (T (subst w g)) = PowerSeries.map (coeffBoundSubst w hw) (coeffBoundLinear i (T' g)) :=
    fun g => PowerSeries.ext fun n => by
      rw [baseChangeMap_coeff, PowerSeries.coeff_map, baseChangeMap_coeff, hcomp, baseChangeSum_apply]
  have E1 : π (coeffBoundLinear i (T f)) = π (PowerSeries.C f) := by
    rw [baseChange_mk_eq]
    intro n hn
    rw [baseChangeMap_coeff, PowerSeries.coeff_C]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [if_pos rfl, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, hT0]
    · rw [if_neg hn0.ne', hk n hn0 hn]
  have hβ : ∀ t, π (coeffBoundLinear i (T (bas t))) = ∑ s, ω (B s t) * γ s := fun t => by
    rw [baseChange_basis hQ hTb t, map_sum]
    simp only [map_mul]
    rfl
  have E2 : ∀ s, π (PowerSeries.C f) * γ s = ∑ r, ω (Mc r s) * γ r := fun s => by
    show π (PowerSeries.C f) * π (PowerSeries.C (bas s)) =
      ∑ r, π (PowerSeries.map (coeffBoundSubst w hw) (PowerSeries.C (M r s))) * π (PowerSeries.C (bas r))
    rw [← map_mul, ← map_mul, (hMd s).2, map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_mul, PowerSeries.map_C, baseChangeSum_apply]
  have E3 : ∀ t, coeffBoundLinear i (T (f * bas t)) =
      ∑ s, PowerSeries.map (coeffBoundSubst w hw) (M' s t) * coeffBoundLinear i (T (bas s)) := fun t => by
    rw [(hMd t).2, map_sum, map_sum]
    simp only [map_mul, hcomp']
    rfl
  have hcol : ∀ t, ∑ r, ω ((Mc * B) r t) * γ r = ∑ r, ω ((B * M') r t) * γ r := fun t => by
    rw [← baseChange_algebraMap, ← baseChange_algebraMap]
    have h1 : π (coeffBoundLinear i (T (f * bas t))) = π (PowerSeries.C f) * π (coeffBoundLinear i (T (bas t))) := by
      rw [map_mul, map_mul, map_mul, E1]
    calc ∑ s, ω (B s t) * ∑ r, ω (Mc r s) * γ r
        = π (PowerSeries.C f) * π (coeffBoundLinear i (T (bas t))) := by
          rw [hβ, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by rw [← E2]; ring
      _ = π (coeffBoundLinear i (T (f * bas t))) := h1.symm
      _ = ∑ s, ω (M' s t) * ∑ r, ω (B r s) * γ r := by
          rw [E3, map_sum]
          exact Finset.sum_congr rfl fun s _ => by rw [map_mul, hβ]; rfl
  have hM' : ∀ s t, coeffBoundComp (M' s t) := fun s t n => by
    show IsBounded (PowerSeries.coeff n (coeffBoundLinear i (T' (M s t))))
    rw [baseChangeMap_coeff]
    exact hT'b _ ((hMd t).1 s) _
  have hz : ∀ t r, π ((Mc * B) r t) = π ((B * M') r t) := by
    intro t
    have := baseChange_coordVector hQ (p ^ N) (fun r => (Mc * B) r t - (B * M') r t)
      (fun r => baseChange_coord_sub
        (by rw [Matrix.mul_apply]; exact baseChange_coord_sum _ _ fun s _ =>
          baseChange_coord_mul (baseChange_coord_C ((hMd s).1 r)) (basis_coord_baseChange hQ hTb s t))
        (by rw [Matrix.mul_apply]; exact baseChange_coord_sum _ _ fun s _ =>
          baseChange_coord_mul (basis_coord_baseChange hQ hTb r s) (hM' s t)))
      (by simp only [map_sub, sub_mul, Finset.sum_sub_distrib]; exact sub_eq_zero.2 (hcol t))
    intro r
    exact sub_eq_zero.1 (by rw [← map_sub]; exact this r)
  have hmat : π.mapMatrix (Mc * B) = π.mapMatrix (B * M') := Matrix.ext fun r t => hz t r
  have hdet := congrArg Matrix.det hmat
  rw [map_mul, map_mul, Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, ← RingHom.map_det,
    ← RingHom.map_det] at hdet
  have hu : IsUnit (π B.det) := (baseChange_basis_unit hQ hT0).map π
  have hN : π (PowerSeries.C (norm w bas f)) = π (coeffBoundLinear i (T' (norm w bas f))) := by
    have e1 : Mc.det = PowerSeries.C (norm w bas f) := by rw [norm, RingHom.map_det]; rfl
    have e2 : M'.det = coeffBoundLinear i (T' (norm w bas f)) := by
      rw [norm, show coeffBoundLinear i (T' (majorantFunction w bas f).det) = ψ' (majorantFunction w bas f).det from rfl, RingHom.map_det]
      rfl
    rw [← e1, ← e2]
    rw [mul_comm (π B.det)] at hdet
    exact hu.mul_right_cancel hdet
  rw [baseChange_mk_eq] at hN
  intro n hn0 hnq
  rw [← baseChangeMap_coeff, hcomp', PowerSeries.coeff_map, ← hN n hnq, PowerSeries.coeff_C, if_neg hn0.ne',
    map_zero]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
