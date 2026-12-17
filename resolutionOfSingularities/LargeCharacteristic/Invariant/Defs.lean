import LargeCharacteristic.MonicSystem

noncomputable section

namespace LargeCharacteristic

open scoped ENNReal

namespace MonicSystem

section Map

variable {V V' ι : Type*} [CommRing V] [CommRing V']

def map [Nontrivial V'] (F : MonicSystem V ι) (φ : V →+* V') : MonicSystem V' ι where
  deg := F.deg
  f i := (F.f i).map φ
  monic i := (F.monic i).map φ
  natDegree_eq i := by rw [(F.monic i).natDegree_map φ, F.natDegree_eq i]
  deg_pos := F.deg_pos

@[simp]
theorem map_deg [Nontrivial V'] (F : MonicSystem V ι) (φ : V →+* V') : (F.map φ).deg = F.deg :=
  rfl

@[simp]
theorem map_f [Nontrivial V'] (F : MonicSystem V ι) (φ : V →+* V') (i : ι) :
    (F.map φ).f i = (F.f i).map φ :=
  rfl

theorem map_map {V'' : Type*} [CommRing V''] [Nontrivial V'] [Nontrivial V'']
    (F : MonicSystem V ι) (φ : V →+* V') (ψ : V' →+* V'') :
    (F.map φ).map ψ = F.map (ψ.comp φ) := by
  cases F
  simp only [map, Polynomial.map_map]

theorem map_id (F : MonicSystem V ι) [Nontrivial V] : F.map (RingHom.id V) = F := by
  cases F
  simp only [map, Polynomial.map_id]

end Map

variable {σ k ι : Type*} [Field k]

def IsWeierstrass (F : MonicSystem (MvPowerSeries σ k) ι) : Prop :=
  ∀ i, (F.f i).map (MvPowerSeries.constantCoeff : MvPowerSeries σ k →+* k) = Polynomial.X ^ F.deg

def weightedPart [Fintype σ] (w : σ → ℝ) (a : ℝ) (g : MvPowerSeries σ k) : MvPowerSeries σ k :=
  fun b => if exponentWeight w b = a then MvPowerSeries.coeff b g else 0

def initialSystem [Fintype σ] (F : MonicSystem (MvPowerSeries σ k) ι) (w : σ → ℝ) :
    MonicSystem (MvPowerSeries σ k) ι where
  deg := F.deg
  f i := Polynomial.X ^ F.deg + ∑ m : Fin F.deg,
    Polynomial.C (weightedPart w ((F.deg : ℝ) - (m : ℕ)) ((F.f i).coeff m)) * Polynomial.X ^ (m : ℕ)
  monic _ := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  natDegree_eq _ := by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt _
  deg_pos := F.deg_pos

end MonicSystem

section ExtendVar

variable (σ k : Type*) [Finite σ] [Field k]

def extendVar : MvPowerSeries σ k →ₐ[k] MvPowerSeries (Option σ) k :=
  MvPowerSeries.substAlgHom (a := fun s => (MvPowerSeries.X (some s) : MvPowerSeries (Option σ) k))
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => MvPowerSeries.constantCoeff_X (R := k) (some s))

end ExtendVar

section Jets

variable (σ ι k : Type*) [Field k]

abbrev JetVar : Type _ :=
  (σ × {b : σ →₀ ℕ // b ≠ 0}) ⊕ (ι × (σ →₀ ℕ)) ⊕ Unit

abbrev JetRing : Type _ :=
  MvPolynomial (JetVar σ ι) k

variable {σ ι k}

open Classical in

def jetH (s : σ) : MvPowerSeries σ (JetRing σ ι k) := fun b =>
  if h : b = 0 then 0 else MvPolynomial.X (Sum.inl (s, ⟨b, h⟩))

def jetC (i : ι) : MvPowerSeries σ (JetRing σ ι k) := fun b =>
  MvPolynomial.X (Sum.inr (Sum.inl (i, b)))

theorem jetH_constantCoeff (s : σ) :
    MvPowerSeries.constantCoeff (jetH (ι := ι) (k := k) s) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  change jetH s 0 = 0
  simp [jetH]

def jetSubst [Finite σ] : MvPowerSeries σ k →+* MvPowerSeries σ (JetRing σ ι k) :=
  (MvPowerSeries.substAlgHom (R := k) (S := JetRing σ ι k)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero (jetH_constantCoeff (ι := ι) (k := k)))).toRingHom

def jetDetEquation [Fintype σ] [DecidableEq σ] : JetRing σ ι k :=
  MvPolynomial.X (Sum.inr (Sum.inr ())) *
      (Matrix.of fun s t : σ => MvPowerSeries.coeff (Finsupp.single t 1) (jetH (ι := ι) (k := k) s)).det - 1

def jetEquation [Finite σ] (F : MonicSystem (MvPowerSeries σ k) ι) (i : ι) (l : ℕ) (b : σ →₀ ℕ) :
    JetRing σ ι k :=
  MvPowerSeries.coeff b ((Polynomial.taylor (jetC i) ((F.f i).map jetSubst)).coeff (F.deg - l))

def JetAdmissible [Fintype σ] {k' : Type*} [Field k'] [Algebra k k']
    (F : MonicSystem (MvPowerSeries σ k) ι) (ρ : JetRing σ ι k →ₐ[k] k') (w : σ → ℝ) : Prop :=
  (∀ s, 0 ≤ w s ∧ w s ≤ 1) ∧
    ∀ i l b, 1 ≤ l → l ≤ F.deg → exponentWeight w b < l → ρ (jetEquation F i l b) = 0

end Jets

end LargeCharacteristic

end
