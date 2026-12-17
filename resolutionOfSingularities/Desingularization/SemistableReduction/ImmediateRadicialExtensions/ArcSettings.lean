import Desingularization.SemistableReduction.ImmediateRadicialExtensions.StableArcs

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields

def boundedMvPowerSeries (j : ℕ) (P : Type u) [NormedField P] : Set (MvPowerSeries (Fin j) P) := {f | Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f}

structure ArcSetting (k K : Type u) [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0) (p : ℕ)
    [Fact p.Prime] where
  P : Type u
  [nf : NormedField P]
  [um : IsUltrametricDist P]
  [alg : Algebra k P]
  [chp : CharP P p]
  big : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P
  η : K →ₐ[k] P
  iso : ∀ g, ‖η g‖ = v g
  F : IntermediateField k P
  a : ℕ
  P₀ : Subfield P
  K' : Subfield P
  N : Subfield P
  affinoidRing : Subring P
  hLF : η.fieldRange ≤ F
  hFL : iterateFrobeniusImage p a F.toSubfield ≤ η.fieldRange.toSubfield
  hP₀ : (∀ c : k, algebraMap k P c ∈ P₀) ∧ P₀ ≤ K' ∧ (∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p = x) ∧
    ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P₀, ‖x‖ = r
  affinoidRing_inclusions : K'.toSubring ≤ affinoidRing ∧ F.toSubfield.toSubring ≤ affinoidRing ∧ affinoidRing ≤ N.toSubring ∧ IsClosed (N : Set P)
  tens : ∀ D, HasTensorNorm (iterateFrobeniusImage p D F.toSubfield) F.toSubfield (iterateFrobeniusImage p D N)
  j : ℕ
  u : Fin j → K'
  opb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u
  sph : Desingularization.AbsorbingWords.SphericallyComplete K'
  bigN : ∀ C : Set P, C.Countable → HasUncountableResidueTranscendence (k := k) ((N : Set P) ∪ C)
  univ : ∀ (M : Subfield P) (x : M →+* P), M ≤ N → (∀ g, ‖x g‖ = ‖(g : P)‖) →
    (∀ (c : k) (h : algebraMap k P c ∈ M), x ⟨_, h⟩ = algebraMap k P c) →
    ∃ g : P ≃ₐ[k] P, (∀ z, ‖g z‖ = ‖z‖) ∧ ∀ z : M, g z = x z
  r : ℕ
  gen : Fin r → affinoidRing
  gen_le : ∀ ν, ‖(gen ν : P)‖ ≤ 1
  aff : ∀ x : affinoidRing, ∃ c : MvPowerSeries (Fin r) K', Desingularization.NonarchimedeanAnalysis.IsRestricted c ∧ (∀ I, ‖coeff I c‖ ≤ ‖(x : P)‖) ∧
    HasSum (fun I : Fin r →₀ ℕ => ((coeff I c : K') : P) * I.prod fun ν e => (gen ν : P) ^ e) (x : P)
  closed : IsClosed (affinoidRing : Set P)
  const : ∀ h ∈ F, h ≠ 0 → ∃ c ∈ K', ‖h - c‖ < ‖h‖
  Dg : ℕ → affinoidRing → affinoidRing
  Dg_le : ∀ m (x : affinoidRing), ‖(x : P)‖ ≤ 1 → ‖(Dg m x : P)‖ ≤ 1 ∧ (‖(x : P)‖ < 1 → ‖(Dg m x : P)‖ < 1)
  Dg_zero : ∀ x, Dg 0 x = x
  Dg_fin : ∀ x : affinoidRing, ‖(x : P)‖ ≤ 1 → ∃ M, ∀ m, M < m → ‖(Dg m x : P)‖ < 1
  Dg_add : ∀ m (x y : affinoidRing), ‖(x : P)‖ ≤ 1 → ‖(y : P)‖ ≤ 1 →
    ‖((Dg m (x + y) - Dg m x - Dg m y : affinoidRing) : P)‖ < 1
  Dg_mul : ∀ m (x y : affinoidRing), ‖(x : P)‖ ≤ 1 → ‖(y : P)‖ ≤ 1 →
    ‖((Dg m (x * y) - ∑ i ∈ Finset.range (m + 1), Dg i x * Dg (m - i) y : affinoidRing) : P)‖ < 1
  Dg_iter : ∀ l m (x : affinoidRing), ‖(x : P)‖ ≤ 1 →
    ‖((Dg l (Dg m x) - ((l + m).choose l : affinoidRing) * Dg (l + m) x : affinoidRing) : P)‖ < 1
  Dg_K : ∀ m (x : affinoidRing), 0 < m → (x : P) ∈ K' → ‖(x : P)‖ ≤ 1 → ‖(Dg m x : P)‖ < 1
  Dg_ne : ∃ x : affinoidRing, ‖(x : P)‖ ≤ 1 ∧ ‖(Dg 1 x : P)‖ = 1
  frobeniusSubgroup : AddSubgroup affinoidRing
  pow_mul_mem_frobeniusSubgroup : ∀ x : affinoidRing, ∀ y ∈ frobeniusSubgroup, x ^ p ^ a * y ∈ frobeniusSubgroup
  mem_frobeniusSubgroup_of_embedding : ∀ g (h : η g ∈ affinoidRing), (⟨η g, h⟩ : affinoidRing) ∈ frobeniusSubgroup
  mem_sup_of_mem_frobeniusSubgroup : ∀ y ∈ frobeniusSubgroup, (y : P) ∈ η.fieldRange.toSubfield ⊔ iterateFrobeniusImage p a N
  exists_mem_frobeniusSubgroup_near_hasseDeriv : ∀ m, ∀ y ∈ frobeniusSubgroup, ‖(y : P)‖ ≤ 1 → ∃ y' ∈ frobeniusSubgroup, ‖((Dg m y - y' : affinoidRing) : P)‖ < 1
  OO : Type u
  [nO : NormedCommRing OO]
  [aO : Algebra P OO]
  O : Subalgebra P (MvPowerSeries (Fin j) P)
  O_eq : (O : Set _) = boundedMvPowerSeries j P
  jC : affinoidRing →+* OO
  jO : O →ₐ[P] OO
  taylor : K' →+* O
  taylor_basis : ∀ i, (taylor (u i) : MvPowerSeries (Fin j) P) = C ((u i : K') : P) + X i
  taylor_const : ∀ g : K', constantCoeff (taylor g : MvPowerSeries (Fin j) P) = g
  norm_taylor_le : ∀ (g : K') I, ‖coeff I (taylor g : MvPowerSeries (Fin j) P)‖ ≤ ‖g‖
  compat : ∀ g : K', jC ⟨g, affinoidRing_inclusions.1 g.2⟩ = jO (taylor g)
  orth : ∀ (s : ℕ) (m : Fin s → affinoidRing), (∀ i, ‖(m i : P)‖ ≤ 1) →
    (∀ c : Fin s → K', ∀ i, ‖c i‖ ≤ ‖∑ i, ((c i : K') : P) * m i‖) →
    ∀ c : Fin s → O, ‖∑ i, jO (c i) * jC (m i)‖ = ⨆ i, Desingularization.NonarchimedeanAnalysis.supNorm (c i : MvPowerSeries (Fin j) P)
  dense : ∀ (f : OO) (ε : ℝ), 0 < ε → ∃ (s : ℕ) (c : Fin s → O) (m : Fin s → affinoidRing),
    ‖f - ∑ i, jO (c i) * jC (m i)‖ < ε
  Good : (OO →ₐ[P] P) → Prop
  good_iff : ∀ x, Good x ↔ (∀ f, ‖x f‖ ≤ ‖f‖) ∧ ∃ e : Fin j → P, (∀ i, ‖e i‖ < 1) ∧
    ∀ c : O, x (jO c) = Desingularization.NonarchimedeanAnalysis.evalTsum e (c : MvPowerSeries (Fin j) P)
  ev : OO →ₐ[P] P
  ev_C : ∀ x : affinoidRing, ev (jC x) = x
  ev_O : ∀ c : O, ev (jO c) = constantCoeff (c : MvPowerSeries (Fin j) P)
  ev_le : ∀ f, ‖ev f‖ ≤ ‖f‖
  lam : P
  lam_mem : lam ∈ P₀ ∧ lam ≠ 0
  act : ∀ h : P ≃ₐ[k] P, IsIsometryFixing (F : Set P) h → ∃ H : OO ≃+* OO, (∀ f, ‖H f‖ = ‖f‖) ∧
    (∀ z : P, H (algebraMap P OO z) = algebraMap P OO (h z)) ∧
    (∀ x : affinoidRing, (x : P) ∈ F → H (jC x) = jC x) ∧ (∀ f, ev (H f) = h (ev f)) ∧
    (∀ x x' : OO →ₐ[P] P, Good x → (∀ f, x' (H f) = h (x f)) → Good x') ∧
    ∀ (y : affinoidRing) (s : ℕ) (c : Fin s → O) (m : Fin s → affinoidRing), ‖(y : P)‖ ≤ 1 →
      (∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (c i : MvPowerSeries (Fin j) P) ≤ 1 ∧ ‖(m i : P)‖ ≤ 1) →
      ‖jC y - H (∑ i, jO (c i) * jC (m i))‖ < 1 → ∀ n : ℕ,
      ‖jC (Dg n y) - (lam / h lam) ^ n • H (∑ i, jO (c i) * jC (Dg n (m i)))‖ < 1
  cnt : ∃ S : Set (Fin r → P), S.Countable ∧ ∀ x, Good x →
    (∃ c : ℝ, c < 1 ∧ ∀ (g : K) (h : η g ∈ affinoidRing), ‖x (jC ⟨η g, h⟩) - η g‖ ≤ c * ‖η g‖) →
    ∃ z ∈ S, ∀ ν, ‖x (jC (gen ν)) - z ν‖ < 1

variable (p : ℕ)

def TateDivisionWithBounds : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CompleteSpace E] (r s : ℕ)
    (M : Set (Fin s → MvPowerSeries (Fin r) E)), (∀ x ∈ M, ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (x i)) → 0 ∈ M →
    (∀ x ∈ M, ∀ y ∈ M, x + y ∈ M) → (∀ c : MvPowerSeries (Fin r) E, Desingularization.NonarchimedeanAnalysis.IsRestricted c → ∀ x ∈ M, c • x ∈ M) →
    ∃ (t : ℕ) (g : Fin t → Fin s → MvPowerSeries (Fin r) E), (∀ l, g l ∈ M) ∧ ∀ x ∈ M,
      ∃ c : Fin t → MvPowerSeries (Fin r) E, (∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (c l)) ∧ x = ∑ l, c l • g l ∧
        ∀ l i, Desingularization.NonarchimedeanAnalysis.supNorm (c l) * Desingularization.NonarchimedeanAnalysis.supNorm (g l i) ≤ ⨆ i', Desingularization.NonarchimedeanAnalysis.supNorm (x i')

noncomputable def additivePolyEval {E R : Type u} [Field E] [CommRing R] [Algebra E R] {N : ℕ}
    (χ : Fin N → Polynomial E) (z : Fin N → R) : R :=
  ∑ i, (χ i).sum fun n c => algebraMap E R c * z i ^ p ^ n

def AdditiveUnwinding : Prop :=
  ∀ (E : Type u) [Field E] [Fact p.Prime] [CharP E p] (N : ℕ) (G : AddSubgroup (Fin N → E)),
    (G : Set (Fin N → E)).Infinite → ∃ G₀ : AddSubgroup (Fin N → E), G₀ ≤ G ∧ (G₀ : Set (Fin N → E)).Finite ∧
    ∀ G₁ : AddSubgroup (Fin N → E), G₀ ≤ G₁ → G₁ ≤ G → (G₁ : Set (Fin N → E)).Finite →
      ∃ (m : ℕ) (χ : Fin m → Fin N → Polynomial E), 0 < m ∧ (∀ l, ∀ z ∈ G₁, additivePolyEval p (χ l) z = 0) ∧
        ∀ f : MvPolynomial (Fin N) E, (∀ z ∈ G, ∀ e ∈ G₁, MvPolynomial.eval (z + e) f = MvPolynomial.eval z f) →
          ∃! f' : MvPolynomial (Fin m) E, ∀ z ∈ G,
            MvPolynomial.eval z f = MvPolynomial.eval (fun l => additivePolyEval p (χ l) z) f'

def AdditiveUnwindingPowerSeries : Prop :=
  ∀ (E : Type u) [Field E] [Fact p.Prime] [CharP E p] (N : ℕ) (ψ : Fin N → PowerSeries E),
    (∀ i n, PowerSeries.coeff n (ψ i) ≠ 0 → ∃ e, n = p ^ e) → ψ ≠ 0 → ∃ M₀ : ℕ, ∀ M, M₀ ≤ M →
      ∃ (m : ℕ) (χ : Fin m → Fin N → Polynomial E), 0 < m ∧
        (∀ l n, PowerSeries.coeff n (additivePolyEval p (χ l) ψ) ≠ 0 → p ^ M ∣ n) ∧
        ∀ f : MvPolynomial (Fin N) E,
          (∀ n, PowerSeries.coeff n (MvPolynomial.aeval ψ f) ≠ 0 → p ^ M ∣ n) →
          ∃! f' : MvPolynomial (Fin m) E,
            MvPolynomial.aeval ψ f = MvPolynomial.aeval (fun l => additivePolyEval p (χ l) ψ) f'

end Desingularization.SemistableReduction.AlgClosedValuedFields
