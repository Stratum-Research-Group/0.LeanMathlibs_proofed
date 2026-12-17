import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Arc
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

def BoundedSet (j : ℕ) (P : Type u) [NormedField P] : Set (MvPowerSeries (Fin j) P) := {f | IsBounded f}

structure ReductionSetting (k K : Type u) [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0) (p : ℕ)
    [Fact p.Prime] where
  P : Type u
  [nf : NormedField P]
  [um : IsUltrametricDist P]
  [alg : Algebra k P]
  [chp : CharP P p]
  big : LargeAction k P
  η : K →ₐ[k] P
  iso : ∀ g, ‖η g‖ = v g
  F : IntermediateField k P
  a : ℕ
  P₀ : Subfield P
  K' : Subfield P
  N : Subfield P
  cone : Subring P
  hLF : η.fieldRange ≤ F
  hFL : power p a F.toSubfield ≤ η.fieldRange.toSubfield
  hP₀ : (∀ c : k, algebraMap k P c ∈ P₀) ∧ P₀ ≤ K' ∧ (∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p = x) ∧
    ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P₀, ‖x‖ = r
  isComplete : K'.toSubring ≤ cone ∧ F.toSubfield.toSubring ≤ cone ∧ cone ≤ N.toSubring ∧ IsClosed (N : Set P)
  tens : ∀ D, TensorIso (power p D F.toSubfield) F.toSubfield (power p D N)
  j : ℕ
  u : Fin j → K'
  opb : IsOrthogonalBasis p u
  sph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K'
  bigN : ∀ C : Set P, C.Countable → IsLargeOver (k := k) ((N : Set P) ∪ C)
  univ : ∀ (M : Subfield P) (x : M →+* P), M ≤ N → (∀ g, ‖x g‖ = ‖(g : P)‖) →
    (∀ (c : k) (h : algebraMap k P c ∈ M), x ⟨_, h⟩ = algebraMap k P c) →
    ∃ g : P ≃ₐ[k] P, (∀ z, ‖g z‖ = ‖z‖) ∧ ∀ z : M, g z = x z
  r : ℕ
  gen : Fin r → cone
  gen_le : ∀ ν, ‖(gen ν : P)‖ ≤ 1
  aff : ∀ x : cone, ∃ c : MvPowerSeries (Fin r) K', IsRestricted c ∧ (∀ I, ‖coeff I c‖ ≤ ‖(x : P)‖) ∧
    HasSum (fun I : Fin r →₀ ℕ => ((coeff I c : K') : P) * I.prod fun ν e => (gen ν : P) ^ e) (x : P)
  closed : IsClosed (cone : Set P)
  const : ∀ h ∈ F, h ≠ 0 → ∃ c ∈ K', ‖h - c‖ < ‖h‖
  Dg : ℕ → cone → cone
  Dg_le : ∀ m (x : cone), ‖(x : P)‖ ≤ 1 → ‖(Dg m x : P)‖ ≤ 1 ∧ (‖(x : P)‖ < 1 → ‖(Dg m x : P)‖ < 1)
  Dg_zero : ∀ x, Dg 0 x = x
  Dg_fin : ∀ x : cone, ‖(x : P)‖ ≤ 1 → ∃ M, ∀ m, M < m → ‖(Dg m x : P)‖ < 1
  Dg_add : ∀ m (x y : cone), ‖(x : P)‖ ≤ 1 → ‖(y : P)‖ ≤ 1 →
    ‖((Dg m (x + y) - Dg m x - Dg m y : cone) : P)‖ < 1
  Dg_mul : ∀ m (x y : cone), ‖(x : P)‖ ≤ 1 → ‖(y : P)‖ ≤ 1 →
    ‖((Dg m (x * y) - ∑ i ∈ Finset.range (m + 1), Dg i x * Dg (m - i) y : cone) : P)‖ < 1
  Dg_iter : ∀ l m (x : cone), ‖(x : P)‖ ≤ 1 →
    ‖((Dg l (Dg m x) - ((l + m).choose l : cone) * Dg (l + m) x : cone) : P)‖ < 1
  Dg_K : ∀ m (x : cone), 0 < m → (x : P) ∈ K' → ‖(x : P)‖ ≤ 1 → ‖(Dg m x : P)‖ < 1
  Dg_ne : ∃ x : cone, ‖(x : P)‖ ≤ 1 ∧ ‖(Dg 1 x : P)‖ = 1
  tangentCone : AddSubgroup cone
  comparison_smul : ∀ x : cone, ∀ y ∈ tangentCone, x ^ p ^ a * y ∈ tangentCone
  comparison_eq : ∀ g (h : η g ∈ cone), (⟨η g, h⟩ : cone) ∈ tangentCone
  comparison_le : ∀ y ∈ tangentCone, (y : P) ∈ η.fieldRange.toSubfield ⊔ power p a N
  tangentCone_degree : ∀ m, ∀ y ∈ tangentCone, ‖(y : P)‖ ≤ 1 → ∃ y' ∈ tangentCone, ‖((Dg m y - y' : cone) : P)‖ < 1
  OO : Type u
  [nO : NormedCommRing OO]
  [aO : Algebra P OO]
  O : Subalgebra P (MvPowerSeries (Fin j) P)
  O_eq : (O : Set _) = BoundedSet j P
  jC : cone →+* OO
  jO : O →ₐ[P] OO
  taylor : K' →+* O
  taylor_u : ∀ i, (taylor (u i) : MvPowerSeries (Fin j) P) = C ((u i : K') : P) + X i
  taylor_const : ∀ g : K', constantCoeff (taylor g : MvPowerSeries (Fin j) P) = g
  taylor_le : ∀ (g : K') I, ‖coeff I (taylor g : MvPowerSeries (Fin j) P)‖ ≤ ‖g‖
  compat : ∀ g : K', jC ⟨g, isComplete.1 g.2⟩ = jO (taylor g)
  orth : ∀ (s : ℕ) (m : Fin s → cone), (∀ i, ‖(m i : P)‖ ≤ 1) →
    (∀ c : Fin s → K', ∀ i, ‖c i‖ ≤ ‖∑ i, ((c i : K') : P) * m i‖) →
    ∀ c : Fin s → O, ‖∑ i, jO (c i) * jC (m i)‖ = ⨆ i, supNorm (c i : MvPowerSeries (Fin j) P)
  dense : ∀ (f : OO) (ε : ℝ), 0 < ε → ∃ (s : ℕ) (c : Fin s → O) (m : Fin s → cone),
    ‖f - ∑ i, jO (c i) * jC (m i)‖ < ε
  Good : (OO →ₐ[P] P) → Prop
  good_iff : ∀ x, Good x ↔ (∀ f, ‖x f‖ ≤ ‖f‖) ∧ ∃ e : Fin j → P, (∀ i, ‖e i‖ < 1) ∧
    ∀ c : O, x (jO c) = evalAt e (c : MvPowerSeries (Fin j) P)
  ev : OO →ₐ[P] P
  ev_C : ∀ x : cone, ev (jC x) = x
  ev_O : ∀ c : O, ev (jO c) = constantCoeff (c : MvPowerSeries (Fin j) P)
  ev_le : ∀ f, ‖ev f‖ ≤ ‖f‖
  lam : P
  lam_mem : lam ∈ P₀ ∧ lam ≠ 0
  act : ∀ h : P ≃ₐ[k] P, IsIsoOver (F : Set P) h → ∃ H : OO ≃+* OO, (∀ f, ‖H f‖ = ‖f‖) ∧
    (∀ z : P, H (algebraMap P OO z) = algebraMap P OO (h z)) ∧
    (∀ x : cone, (x : P) ∈ F → H (jC x) = jC x) ∧ (∀ f, ev (H f) = h (ev f)) ∧
    (∀ x x' : OO →ₐ[P] P, Good x → (∀ f, x' (H f) = h (x f)) → Good x') ∧
    ∀ (y : cone) (s : ℕ) (c : Fin s → O) (m : Fin s → cone), ‖(y : P)‖ ≤ 1 →
      (∀ i, supNorm (c i : MvPowerSeries (Fin j) P) ≤ 1 ∧ ‖(m i : P)‖ ≤ 1) →
      ‖jC y - H (∑ i, jO (c i) * jC (m i))‖ < 1 → ∀ n : ℕ,
      ‖jC (Dg n y) - (lam / h lam) ^ n • H (∑ i, jO (c i) * jC (Dg n (m i)))‖ < 1
  cnt : ∃ S : Set (Fin r → P), S.Countable ∧ ∀ x, Good x →
    (∃ c : ℝ, c < 1 ∧ ∀ (g : K) (h : η g ∈ cone), ‖x (jC ⟨η g, h⟩) - η g‖ ≤ c * ‖η g‖) →
    ∃ z ∈ S, ∀ ν, ‖x (jC (gen ν)) - z ν‖ < 1

variable (p : ℕ)

def tateAlgebra : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CompleteSpace E] (r s : ℕ)
    (M : Set (Fin s → MvPowerSeries (Fin r) E)), (∀ x ∈ M, ∀ i, IsRestricted (x i)) → 0 ∈ M →
    (∀ x ∈ M, ∀ y ∈ M, x + y ∈ M) → (∀ c : MvPowerSeries (Fin r) E, IsRestricted c → ∀ x ∈ M, c • x ∈ M) →
    ∃ (t : ℕ) (g : Fin t → Fin s → MvPowerSeries (Fin r) E), (∀ l, g l ∈ M) ∧ ∀ x ∈ M,
      ∃ c : Fin t → MvPowerSeries (Fin r) E, (∀ l, IsRestricted (c l)) ∧ x = ∑ l, c l • g l ∧
        ∀ l i, supNorm (c l) * supNorm (g l i) ≤ ⨆ i', supNorm (x i')

noncomputable def applyMap {E R : Type u} [Field E] [CommRing R] [Algebra E R] {N : ℕ}
    (χ : Fin N → Polynomial E) (z : Fin N → R) : R :=
  ∑ i, (χ i).sum fun n c => algebraMap E R c * z i ^ p ^ n

def unwinding : Prop :=
  ∀ (E : Type u) [Field E] [Fact p.Prime] [CharP E p] (N : ℕ) (G : AddSubgroup (Fin N → E)),
    (G : Set (Fin N → E)).Infinite → ∃ G₀ : AddSubgroup (Fin N → E), G₀ ≤ G ∧ (G₀ : Set (Fin N → E)).Finite ∧
    ∀ G₁ : AddSubgroup (Fin N → E), G₀ ≤ G₁ → G₁ ≤ G → (G₁ : Set (Fin N → E)).Finite →
      ∃ (m : ℕ) (χ : Fin m → Fin N → Polynomial E), 0 < m ∧ (∀ l, ∀ z ∈ G₁, applyMap p (χ l) z = 0) ∧
        ∀ f : MvPolynomial (Fin N) E, (∀ z ∈ G, ∀ e ∈ G₁, MvPolynomial.eval (z + e) f = MvPolynomial.eval z f) →
          ∃! f' : MvPolynomial (Fin m) E, ∀ z ∈ G,
            MvPolynomial.eval z f = MvPolynomial.eval (fun l => applyMap p (χ l) z) f'

def unwindingFun : Prop :=
  ∀ (E : Type u) [Field E] [Fact p.Prime] [CharP E p] (N : ℕ) (ψ : Fin N → PowerSeries E),
    (∀ i n, PowerSeries.coeff n (ψ i) ≠ 0 → ∃ e, n = p ^ e) → ψ ≠ 0 → ∃ M₀ : ℕ, ∀ M, M₀ ≤ M →
      ∃ (m : ℕ) (χ : Fin m → Fin N → Polynomial E), 0 < m ∧
        (∀ l n, PowerSeries.coeff n (applyMap p (χ l) ψ) ≠ 0 → p ^ M ∣ n) ∧
        ∀ f : MvPolynomial (Fin N) E,
          (∀ n, PowerSeries.coeff n (MvPolynomial.aeval ψ f) ≠ 0 → p ^ M ∣ n) →
          ∃! f' : MvPolynomial (Fin m) E,
            MvPolynomial.aeval ψ f = MvPolynomial.aeval (fun l => applyMap p (χ l) ψ) f'

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
