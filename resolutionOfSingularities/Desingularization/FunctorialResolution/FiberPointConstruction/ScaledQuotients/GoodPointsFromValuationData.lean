import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.SmoothPairIndependence.GoodPoints
namespace Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.GoodPointsFromValuationData
universe u v

section

noncomputable section

section

variable {L : Type v} [CommRing L]

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower (r : L) (ν : ℕ × ℕ) : L := r ^ (ν.1 + ν.2)

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower_zero (r : L) : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r 0 = 1 := by simp [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower]

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower_add (r : L) (ν ν' : ℕ × ℕ) : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r (ν + ν') = _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r ν * _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r ν' := by
  simp only [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower, Prod.fst_add, Prod.snd_add, ← pow_add]; ring_nf

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower_succ_left (r : L) (n n' : ℕ) : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r (n + 1, n') = 1 * _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r (n, n' + 1) := by
  simp only [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower, one_mul]; ring_nf

end

section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K}
  {L : Type v} [CommRing L] {D : Subring L} {ψ : K →+* L} {κ : Type u} [Field κ]
  {η : D →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ} {N : ℕ × ℕ → _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ} {δ : ℕ × ℕ → L} {hmem : ∀ ν x, x ∈ Q.piece ν → δ ν * ψ x ∈ D}

variable (hdiv : ∀ ν x (hx : x ∈ Q.piece ν), N ν ∣ η ⟨δ ν * ψ x, hmem ν x hx⟩)

open Classical in
def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient (ν : ℕ × ℕ) (x : K) : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ :=
  if hx : x ∈ Q.piece ν then Classical.choose (hdiv ν x hx) else 0

include hdiv in
lemma _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_spec {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) : η ⟨δ ν * ψ x, hmem ν x hx⟩ = N ν * _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient hdiv ν x := by
  unfold _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient; rw [dif_pos hx]; exact Classical.choose_spec (hdiv ν x hx)

variable (hN : ∀ ν, N ν ≠ 0)

include hN in
lemma _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_eq {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) {c : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ} (h : N ν * c = η ⟨δ ν * ψ x, hmem ν x hx⟩) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient hdiv ν x = c :=
  mul_left_cancel₀ (hN ν) (by rw [← _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_spec hdiv hx, h])

include hN in
lemma _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_zero (ν : ℕ × ℕ) : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient hdiv ν 0 = 0 := by
  refine _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_eq hdiv hN (zero_mem _) ?_
  rw [mul_zero]
  have : (⟨δ ν * ψ 0, hmem ν 0 (zero_mem _)⟩ : D) = 0 := Subtype.ext (by simp)
  rw [this, map_zero]

include hN in
lemma _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_add {ν : ℕ × ℕ} {x y : K} (hx : x ∈ Q.piece ν) (hy : y ∈ Q.piece ν) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient hdiv ν (x + y) = _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient hdiv ν x + _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient hdiv ν y := by
  refine _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_eq hdiv hN (add_mem hx hy) ?_
  rw [mul_add, ← _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_spec hdiv hx, ← _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_spec hdiv hy, ← map_add]
  congr 1; apply Subtype.ext; simp [mul_add]

include hN in
lemma _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_sum {ν : ℕ × ℕ} {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ Q.piece ν) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient hdiv ν (∑ i ∈ s, f i) = ∑ i ∈ s, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient hdiv ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_zero hdiv hN]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_add hdiv hN (hf a (Finset.mem_insert_self a s))
        (sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

variable (hadd : ∀ ν ν', N (ν + ν') = N ν * N ν') (hδadd : ∀ ν ν', δ (ν + ν') = δ ν * δ ν')

include hN hadd hδadd in
lemma _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_mul {a b ν : ℕ × ℕ} (hab : a + b = ν) {x y : K} (hx : x ∈ Q.piece a) (hy : y ∈ Q.piece b) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient hdiv ν (x * y) = _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient hdiv a x * _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient hdiv b y := by
  subst hab
  refine _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_eq hdiv hN (Q.mul_mem_piece _ _ _ _ hx hy) ?_
  rw [hadd, show N a * N b * (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient hdiv a x * _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient hdiv b y) = (N a * _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient hdiv a x) * (N b * _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient hdiv b y) by ring,
    ← _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_spec hdiv hx, ← _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_spec hdiv hy, ← map_mul]
  congr 1; apply Subtype.ext; simp only [Subring.coe_mul, map_mul, hδadd]; ring

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotientCoeffwise (s : Q.bigradedAlgebra) : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (ℕ × ℕ) :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset (s : AddMonoidAlgebra K (ℕ × ℕ)).coeff.support
    (fun ν => _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient hdiv ν ((s : AddMonoidAlgebra K (ℕ × ℕ)).coeff ν)) (by
      intro ν hne
      rw [Finsupp.mem_support_iff]
      intro h0; apply hne; rw [h0]; exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_zero hdiv hN ν))

lemma _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.coeff_scaledQuotientCoeffwise (s : Q.bigradedAlgebra) (ν : ℕ × ℕ) :
    (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotientCoeffwise hdiv hN s).coeff ν = _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient hdiv ν ((s : AddMonoidAlgebra K (ℕ × ℕ)).coeff ν) := rfl

variable (h0 : N 0 = 1) (hδ0 : δ 0 = 1)

include hadd h0 hδadd hδ0 in
def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotientHom : Q.bigradedAlgebra →+* AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (ℕ × ℕ) where
  toFun := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotientCoeffwise hdiv hN
  map_one' := by
    classical
    refine AddMonoidAlgebra.ext (Finsupp.ext fun ν => ?_)
    rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.coeff_scaledQuotientCoeffwise, OneMemClass.coe_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h
      refine _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_eq hdiv hN Q.one_mem_piece ?_
      rw [h0, mul_one]
      have : (⟨δ 0 * ψ 1, hmem 0 1 Q.one_mem_piece⟩ : D) = 1 := Subtype.ext (by simp [hδ0])
      rw [this, map_one]
    · exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_zero hdiv hN ν
  map_mul' s t := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun ν => ?_)
    have hs := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.coeff_mem_of_mem_bigraded Q s.2
    have ht := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.coeff_mem_of_mem_bigraded Q t.2
    rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.coeff_scaledQuotientCoeffwise, MulMemClass.coe_mul,
      AddMonoidAlgebra.coeff_mul_antidiag _ _ ν (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.antidiagonalPairs ν) _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.mem_antidiagonalPairs,
      AddMonoidAlgebra.coeff_mul_antidiag _ _ ν (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.antidiagonalPairs ν) _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.mem_antidiagonalPairs,
      _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_sum hdiv hN]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.coeff_scaledQuotientCoeffwise, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.coeff_scaledQuotientCoeffwise]
      exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_mul hdiv hN hadd hδadd (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.mem_antidiagonalPairs.1 hp) (hs p.1) (ht p.2)
    · intro p hp
      rw [← _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.mem_antidiagonalPairs.1 hp]
      exact Q.mul_mem_piece _ _ _ _ (hs p.1) (ht p.2)
  map_zero' := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun ν => ?_)
    rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.coeff_scaledQuotientCoeffwise, ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_zero hdiv hN]
    rfl
  map_add' s t := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun ν => ?_)
    rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.coeff_scaledQuotientCoeffwise, AddMemClass.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_add hdiv hN (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.coeff_mem_of_mem_bigraded Q s.2 ν) (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.coeff_mem_of_mem_bigraded Q t.2 ν)]
    rfl

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.evaluation : Q.bigradedAlgebra →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.augmentation.comp (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotientHom hdiv hN hadd hδadd h0 hδ0)

lemma _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.evaluation_eq_scaledQuotient {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.evaluation hdiv hN hadd hδadd h0 hδ0 (Q.generator hx) = _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient hdiv ν x := by
  classical
  have : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotientHom hdiv hN hadd hδadd h0 hδ0 (Q.generator hx) = AddMonoidAlgebra.single ν (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient hdiv ν x) := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun μ => ?_)
    change (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotientCoeffwise hdiv hN (Q.generator hx)).coeff μ = _
    rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.coeff_scaledQuotientCoeffwise, _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.coe_homogeneousElement, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_zero hdiv hN μ
  rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.evaluation, RingHom.comp_apply, this, _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.augmentation, AddMonoidAlgebra.liftNCRingHom_single]
  simp

lemma _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.evaluation_mul_norm {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.evaluation hdiv hN hadd hδadd h0 hδ0 (Q.generator hx) * N ν = η ⟨δ ν * ψ x, hmem ν x hx⟩ := by
  rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.evaluation_eq_scaledQuotient, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.scaledQuotient_spec hdiv hx, mul_comm]

end

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K)
  {L : Type v} [CommRing L] (D : Subring L) (ψ : K →+* L) {κ : Type u} [Field κ]
  (η : D →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (δ : ℕ × ℕ → L) (N : ℕ × ℕ → _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.exists_fiberPoint_of_divisibility (hδ0 : δ 0 = 1) (hδadd : ∀ ν ν', δ (ν + ν') = δ ν * δ ν') (hN : ∀ ν, N ν ≠ 0) (h0 : N 0 = 1)
    (hadd : ∀ ν ν', N (ν + ν') = N ν * N ν') (hmem : ∀ ν x, x ∈ Q.piece ν → δ ν * ψ x ∈ D)
    (hdiv : ∀ ν x (hx : x ∈ Q.piece ν), N ν ∣ η ⟨δ ν * ψ x, hmem ν x hx⟩)
    (hgood : ∃ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
      (u₁ u₂ : (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)ˣ), η ⟨δ _ * ψ m₁, hmem _ _ h₁⟩ = u₁ * N (n + 1, 0) ∧
        η ⟨δ _ * ψ m₂, hmem _ _ h₂⟩ = u₂ * N (0, n' + 1)) :
    ∃ P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), ∀ ν x (hx : x ∈ Q.piece ν), P.eval (Q.generator hx) * N ν = η ⟨δ ν * ψ x, hmem ν x hx⟩ := by
  obtain ⟨n, n', m₁, m₂, h₁, h₂, u₁, u₂, e₁, e₂⟩ := hgood
  have key := fun ν x (hx : x ∈ Q.piece ν) => _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.evaluation_mul_norm hdiv hN hadd hδadd h0 hδ0 hx
  refine ⟨⟨_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.evaluation hdiv hN hadd hδadd h0 hδ0, n, n', m₁, m₂, h₁, h₂, ?_⟩, key⟩
  have a₁ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.evaluation hdiv hN hadd hδadd h0 hδ0 (Q.generator h₁) = u₁ := mul_right_cancel₀ (hN _) (by rw [key, e₁])
  have a₂ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.evaluation hdiv hN hadd hδadd h0 hδ0 (Q.generator h₂) = u₂ := mul_right_cancel₀ (hN _) (by rw [key, e₂])
  rw [a₁, a₂]; exact u₁.isUnit.mul u₂.isUnit

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.isT_of_valuation_data (hN : ∀ ν, N ν ≠ 0) (hmem : ∀ ν x, x ∈ Q.piece ν → δ ν * ψ x ∈ D) (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ))
    (hP : ∀ ν x (hx : x ∈ Q.piece ν), P.eval (Q.generator hx) * N ν = η ⟨δ ν * ψ x, hmem ν x hx⟩) (τ : L) (hτ : τ ∈ D)
    (hδfl : ∀ n n', δ (n + 1, n') = τ * δ (n, n' + 1)) (t : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
    (ht : ∀ n n', N (n, n' + 1) * η ⟨τ, hτ⟩ = t * N (n + 1, n')) : P.HasParameter t := by
  intro n n' x h
  apply mul_right_cancel₀ (hN (n + 1, n'))
  rw [hP, show t * P.eval (Q.generator h) * N (n + 1, n') = P.eval (Q.generator h) * (t * N (n + 1, n')) by ring, ← ht,
    ← mul_assoc, hP, ← map_mul]
  congr 1; apply Subtype.ext
  simp only [Subring.coe_mul, hδfl]; ring

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ev_algebraMap_of_valuation_data {k : Type*} [Field k] [Algebra k A] [Algebra k κ] (hδ0 : δ 0 = 1) (h0 : N 0 = 1)
    (hmem : ∀ ν x, x ∈ Q.piece ν → δ ν * ψ x ∈ D) (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ))
    (hP : ∀ ν x (hx : x ∈ Q.piece ν), P.eval (Q.generator hx) * N ν = η ⟨δ ν * ψ x, hmem ν x hx⟩)
    (hk : ∀ (c : k) (h : ψ (algebraMap A K (algebraMap k A c)) ∈ D), η ⟨_, h⟩ = algebraMap k (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) c) :
    ∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) c := by
  intro c
  have hx := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.algebraMap_mem_degree_zero Q (algebraMap k A c)
  have h1 := hP 0 _ hx
  rw [h0, mul_one] at h1
  have hm : ψ (algebraMap A K (algebraMap k A c)) ∈ D := by
    have := hmem 0 _ hx; rwa [hδ0, one_mul] at this
  rw [_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.algebraMap_bigraded_eq_homogeneousElement, h1, ← hk c hm]
  congr 1; apply Subtype.ext; simp [hδ0]

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodPoint_of_valuation_data {k : Type u} [Field k] [Algebra k A] {q m : ℕ} [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)]
    (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) [Algebra k κ] (hδ0 : δ 0 = 1) (hN : ∀ ν, N ν ≠ 0) (h0 : N 0 = 1)
    (hmem : ∀ ν x, x ∈ Q.piece ν → δ ν * ψ x ∈ D) (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ))
    (hP : ∀ ν x (hx : x ∈ Q.piece ν), P.eval (Q.generator hx) * N ν = η ⟨δ ν * ψ x, hmem ν x hx⟩) (τ : L) (hτ : τ ∈ D)
    (hδfl : ∀ n n', δ (n + 1, n') = τ * δ (n, n' + 1)) (t : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
    (ht : ∀ n n', N (n, n' + 1) * η ⟨τ, hτ⟩ = t * N (n + 1, n'))
    (hk : ∀ (c : k) (h : ψ (algebraMap A K (algebraMap k A c)) ∈ D), η ⟨_, h⟩ = algebraMap k (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) c)
    (ht0 : 0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm t) (ht1 : _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm t < 1) : S.IsGoodPoint P t :=
  _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.goodPoint_of_parameter Q S P t (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ev_algebraMap_of_valuation_data Q D ψ η δ N hδ0 h0 hmem P hP hk)
    (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.isT_of_valuation_data Q D ψ η δ N hN hmem P hP τ hτ hδfl t ht) ht0 ht1

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.fiberPointOver_of_valuation_data (hN : ∀ ν, N ν ≠ 0) (hmem : ∀ ν x, x ∈ Q.piece ν → δ ν * ψ x ∈ D) (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ))
    (hP : ∀ ν x (hx : x ∈ Q.piece ν), P.eval (Q.generator hx) * N ν = η ⟨δ ν * ψ x, hmem ν x hx⟩)
    (X : Subalgebra A K) (hX : ∀ f ∈ X, ψ f ∈ D)
    (hrep : ∀ f : X, ∃ (ν : ℕ × ℕ) (xa xb : K) (ha : xa ∈ Q.piece ν) (hb : xb ∈ Q.piece ν),
      (f : K) * xb = xa ∧ η ⟨δ ν * ψ xb, hmem ν xb hb⟩ ≠ 0) :
    _root_.Desingularization.FunctorialResolution.PointLiesOver P (η.comp ((ψ.comp X.val.toRingHom).codRestrict D (fun f => hX f.1 f.2))) := by
  refine ⟨?_, ?_⟩
  · intro f ν xa xb ha hb hf _
    apply mul_right_cancel₀ (hN ν)
    rw [hP, mul_assoc, hP, RingHom.comp_apply, ← map_mul]
    congr 1
    apply Subtype.ext
    simp [← hf]; ring
  · intro f
    obtain ⟨ν, xa, xb, ha, hb, hf, hne⟩ := hrep f
    refine ⟨ν, xa, xb, ha, hb, hf, fun h0 => hne ?_⟩
    rw [← hP ν xb hb, h0, zero_mul]

end

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.GoodPointsFromValuationData
