import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.VerticalLevelIdeal
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

def ExistsChartStrataGeneralize : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K]
    [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L V) (R : Subalgebra g.vE.integer K),
    Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety V → (∀ R' ∈ V, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) R') →
    (∀ R' ∈ V, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R' → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L R' ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R' ∈ V) → R ∈ V → Desingularization.SemistableReduction.LevelSubrings.IsVertical g R →
    ∃ A : Subalgebra kk L.formField, Desingularization.LogRegularModels.IsAffineChart A ∧ L.comapSubalgebra R ∈ Desingularization.LogRegularModels.spec A ∧ Desingularization.LogRegularModels.spec A ⊆ s.𝒳 ∧
      ∀ R₁ ∈ V, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R₁ → L.comapSubalgebra R₁ ∈ Desingularization.LogRegularModels.spec A → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R₁

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u
section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem laurentMonomial_mem_monomials_of_forall_mem {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {r₀ m : ℕ} (e : Fin r₀ → Kˣ)
    (he : ∀ i, (e i : K) ∈ Set.range L.incl) (τ : Fin m → Fin r₀ → ℤ) (S₁ : Subalgebra kk L.formField)
    (hmem : ∀ b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he) b ∈ S₁) (a : Fin (r₀ + 1) → ℤ) (ha : a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he) a ∈ Desingularization.LogRegularModels.monomials L.uniformizerIdeal S₁ := by
  refine ⟨hmem a ha, Units.ne_zero _, fun z hz => ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.1 hz
  have hp : L.formUniformizer ∈ S₁ := by
    have := hmem _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.single_last_mem_levelMonoid τ)
    have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates_prod_zpow_single_last L e he 1
    rw [one_smul, pow_one] at h1
    rwa [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial, h1] at this
  have hyS : y • L.formUniformizer ∈ S₁ := by rw [Subalgebra.smul_def, smul_eq_mul]; exact S₁.mul_mem y.2 hp
  obtain ⟨N, hN⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_nsmul_single_last_sub_mem_levelMonoid τ a
  refine ⟨hyS, N, Submodule.mem_span_singleton.2 ⟨y ^ N * ⟨_, hmem _ hN⟩, ?_⟩⟩
  rw [smul_pow, ← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates_prod_zpow_single_last L e he N]
  simp only [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul, SubmonoidClass.coe_pow, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]
  rw [mul_assoc, ← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates_prod_zpow_add]
  congr 3; funext j; simp

theorem pow_mem_monomials {K : Type u} [Field K] [Algebra g.Eb K] {R : Subalgebra g.vE.integer K} {x : K}
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) R) (c : ℕ) : x ^ c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) R := by
  obtain ⟨hxR, hx0, hrad⟩ := hx
  refine ⟨R.pow_mem hxR c, pow_ne_zero c hx0, fun z hz => ?_⟩
  obtain ⟨hzR, N, hN⟩ := hrad hz
  refine ⟨hzR, N * c, ?_⟩
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hN
  refine Submodule.mem_span_singleton.2 ⟨b ^ c, ?_⟩
  rw [pow_mul, ← hb]
  simp only [Subalgebra.smul_def, smul_eq_mul, SubmonoidClass.coe_pow]
  ring
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u
section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem laurentMonomial_mem_comapSet_monomialWeightIdeal {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    {V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)} {L₂ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)} {n : ℕ} {r : Fin n → ℕ}
    {Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)} {ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ} {le : Fin n → Fin n → Prop}
    {gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)}
    {cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n} {idx : Fin n → Fin h}
    {ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)} {c : ℕ}
    {T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))} {ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ}
    {L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)} {k : ℕ}
    (hS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev) (hO : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω)
    (hk : ∀ j, ∀ s ∈ T j, ∀ w ∈ s, 0 ≤ ω j w + k) (i : Fin h) (hϖ : (L i).ϖ ^ c = (L₂ i).ϖ)
    {R R₁ : Subalgebra g.vE.integer (K i)} (hRV : R ∈ V i) (hRv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hR₁V : R₁ ∈ V i) (hR₁v : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R₁)
    (hst : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R₁) (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i) R))
    (he₂ : ∀ a, (C.e a : K i) ∈ Set.range (L₂ i).incl) (he : ∀ a, (C.e a : K i) ∈ Set.range (L i).incl)
    (τ₂ : Fin C.m → Fin C.r → ℤ) (hτ₂ : ∀ s a, g.vE (C.t s a : g.Eb) = g.vE (L₂ i).ϖ ^ τ₂ s a)
    (E : (Fin (C.r + 1) → ℤ) ≃+ ((Fin (r (cellAt i R)) → ℤ) →+ ℤ))
    (hcc : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsCellChart (L₂ i) C.e he₂ τ₂ (Vc (cellAt i R)) (ℓ (cellAt i R)) (ev i (cellAt i R)) E)
    (hmem : ∀ b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid (fun s a => (c : ℤ) * τ₂ s a), Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) b ∈ (L i).comapSubalgebra R₁)
    (f : Fin (C.r + 1) → ℤ) (hf : f ∈ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) f ∈ (L i).comapSet (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R₁) := by
  have hT := hO.2.1 (cellAt i R)
  have hnn : ∀ v ∈ Vc (cellAt i R), 0 ≤ E (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c f) v :=
    Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.nonneg_of_nonneg_on_cells hT (E (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c f)) fun s hs w hw =>
      le_trans (mul_nonneg (Int.natCast_nonneg c) (hk _ s hs w hw)) (hf s hs w hw)
  have hsc : Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂ := (hcc.2.2 _).2 hnn
  have hfQ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelMonoid_natCast_mul_iff τ₂ c f).2 hsc
  have hx : (L i).incl (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) f) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials (L i) R₁ :=
    ⟨(Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_monomials_iff _ _ _).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_mem_monomials_of_forall_mem (L i) C.e he _ _ hmem f hfQ), ⟨_, rfl⟩⟩
  have hpw := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_levelCoordinates_prod_zpow_pow (L₂ i) (L i) c hϖ C.e he₂ he f
  have hm : (L₂ i).incl ((∏ j, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L₂ i) C.e he₂ j ^ (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c f) j : (L₂ i).formFieldˣ) : (L₂ i).formField) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials (L₂ i) R₁ :=
    ⟨by rw [← hpw]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.pow_mem_monomials hx.1 c, ⟨_, rfl⟩⟩
  have hmR := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials_subset_levelMonomials_stratum (L₂ i) R (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_prod_zpow_mem_monomials (L₂ i) R hRv C he₂ τ₂ hτ₂ _ hsc)
  have hle : le (cellAt i R₁) (cellAt i R) :=
    (hS.2.2.2.2.2.2.1 i (cellAt i R) (cellAt i R₁) (hS.2.2.1 i R hRV hRv).1 (hS.2.2.1 i R₁ hR₁V hR₁v).1).2
      ⟨R, hRV, R₁, hR₁V, hRv, hR₁v, rfl, rfl, hst⟩
  show (L i).incl (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) f) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R₁
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal, if_pos hR₁v]
  refine Submodule.subset_span ⟨hx, _, hm, ?_, fun t ht w hw => ?_⟩
  · show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R₁ ((L i).incl ((∏ j, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he j ^ f j : (L i).formFieldˣ) : (L i).formField) ^ c / _)
    rw [hpw, div_self hm.1.2.1]
    exact ⟨R₁.one_mem, one_ne_zero, by rw [inv_one]; exact R₁.one_mem⟩
  · rw [← hS.2.2.2.2.2.2.2 i R hRV R₁ hR₁V hRv hR₁v hle _ hmR w, hcc.2.1 _ hsc,
      ← hO.2.2.2.2.2.1 _ _ hle t ht w hw]
    exact hf _ (hO.2.2.2.1 _ _ hle t ht) _ (Finset.mem_image_of_mem _ hw)
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u
section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem isUnitIn_of_pow {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Subalgebra k K} {x : K} (hx : x ∈ S) {c : ℕ}
    (hc : 1 ≤ c) (h : Desingularization.LogRegularModels.IsUnitIn S (x ^ c)) : Desingularization.LogRegularModels.IsUnitIn S x := by
  have hx0 : x ≠ 0 := fun h0 => h.2.1 (by rw [h0, zero_pow (by omega)])
  refine ⟨hx, hx0, ?_⟩
  have : x⁻¹ = x ^ (c - 1) * (x ^ c)⁻¹ := by
    rw [← pow_sub_one_mul (by omega : c ≠ 0) x, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx0), one_mul]
  rw [this]; exact S.mul_mem (S.pow_mem hx _) h.2.2

theorem isUnitIn_mul_of_subalgebra {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Subalgebra k K} {x y : K}
    (hx : Desingularization.LogRegularModels.IsUnitIn S x) (hy : Desingularization.LogRegularModels.IsUnitIn S y) : Desingularization.LogRegularModels.IsUnitIn S (x * y) :=
  ⟨S.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact S.mul_mem hx.2.2 hy.2.2⟩

theorem laurentMonomial_add {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (a + b) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b := by
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2; funext j; rw [Pi.add_apply, zpow_add]

theorem laurentMonomial_nsmul {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (N : ℕ) (a : Fin r → ℤ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (N • a) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a ^ N := by
  induction N with
  | zero => simp [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]
  | succ N ih => rw [succ_nsmul, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_add, ih, pow_succ]

def powExponentLift {r₀ : ℕ} (c : ℕ) (b : Fin (r₀ + 1) → ℤ) : Fin (r₀ + 1) → ℤ :=
  fun t => if t = Fin.last r₀ then (c : ℤ) * b t else b t

theorem powExponent_powExponentLift {r₀ : ℕ} (c : ℕ) (b : Fin (r₀ + 1) → ℤ) : Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponentLift c b) = (c : ℤ) • b := by
  funext t; by_cases ht : t = Fin.last r₀ <;> simp [Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponentLift, ht]

theorem powMonomialClass_powExponentLift {r₀ r : ℕ} (E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ)) (c : ℕ) (u : (Fin r → ℤ) →+ ℤ) :
    Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powMonomialClass E c (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponentLift c (E.symm u)) = (c : ℤ) • u := by
  show E (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c _) = _
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponent_powExponentLift, map_zsmul, AddEquiv.apply_symm_apply]
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u
section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem mem_spanIn_laurentMonomial_of_pow_div_isUnitIn (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    {V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)} {L₂ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)} {n : ℕ} {r : Fin n → ℕ}
    {Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)} {ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ} {le : Fin n → Fin n → Prop}
    {gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)}
    {cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n} {idx : Fin n → Fin h}
    {ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)} {c : ℕ}
    {T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))} {ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ}
    {L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)} {k : ℕ}
    (hS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev) (hO : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω)
    (i : Fin h) (hϖ : (L i).ϖ ^ c = (L₂ i).ϖ)
    {R R₁ : Subalgebra g.vE.integer (K i)} (hRV : R ∈ V i) (hRv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hR₁V : R₁ ∈ V i) (hR₁v : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R₁)
    (hst : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R₁) (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i) R))
    (he₂ : ∀ a, (C.e a : K i) ∈ Set.range (L₂ i).incl) (he : ∀ a, (C.e a : K i) ∈ Set.range (L i).incl)
    (τ₂ : Fin C.m → Fin C.r → ℤ) (hτ₂ : ∀ s a, g.vE (C.t s a : g.Eb) = g.vE (L₂ i).ϖ ^ τ₂ s a)
    (E : (Fin (C.r + 1) → ℤ) ≃+ ((Fin (r (cellAt i R)) → ℤ) →+ ℤ))
    (hcc : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsCellChart (L₂ i) C.e he₂ τ₂ (Vc (cellAt i R)) (ℓ (cellAt i R)) (ev i (cellAt i R)) E)
    {A : Subalgebra kk (L i).formField} {c' d' : ℕ} {y' : Fin c' → (L i).formField} {W' : Fin d' → (L i).formField} {a₀ : Fin (C.r + 1) → ℤ}
    (hLC : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart (L i).uniformizerIdeal A (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid (fun s a => (c : ℤ) * τ₂ s a)) y' W' a₀)
    (hS₁A : (L i).comapSubalgebra R₁ ∈ Desingularization.LogRegularModels.spec A)
    (hunits : ∀ m ∈ Desingularization.LogRegularModels.monomials (L i).uniformizerIdeal ((L i).comapSubalgebra R₁), Desingularization.LogRegularModels.IsUnitIn ((L i).comapSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R₁)) m →
      Desingularization.LogRegularModels.IsUnitIn ((L i).comapSubalgebra R₁) m)
    (F : Finset (Fin (C.r + 1) → ℤ))
    (hF : ∀ a ∈ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k, ∃ f ∈ F, a - f ∈ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.dualConeMonoid E c (Vc (cellAt i R)))
    (y : (L i).formField) (hy : y ∈ Desingularization.LogRegularModels.monomials (L i).uniformizerIdeal ((L i).comapSubalgebra R₁))
    (m : K i) (hm : m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials (L₂ i) R₁) (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R₁ ((L i).incl y ^ c / m))
    (hineq : ∀ t ∈ T (cellAt i R₁), ∀ w ∈ t, (c : ℤ) * (ω (cellAt i R₁) w + k) ≤ ev i (cellAt i R₁) m w) :
    y ∈ Desingularization.LogRegularModels.spanIn ((L i).comapSubalgebra R₁) {z | ∃ f ∈ F, z = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) f} := by
  classical
  have hc1 : 1 ≤ c := hO.1
  have hmem : ∀ b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid (fun s a => (c : ℤ) * τ₂ s a), Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) b ∈ (L i).comapSubalgebra R₁ :=
    fun b hb => Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.FacetFunctionals.laurentMonomial_mem_of_mem hLC hS₁A hb
  have hQ : ∀ a, a ∈ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.dualConeMonoid E c (Vc (cellAt i R)) ↔ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid (fun s a => (c : ℤ) * τ₂ s a) :=
    fun a => (hcc.2.2 (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c a)).symm.trans (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelMonoid_natCast_mul_iff τ₂ c a).symm
  have hle : le (cellAt i R₁) (cellAt i R) :=
    (hS.2.2.2.2.2.2.1 i (cellAt i R) (cellAt i R₁) (hS.2.2.1 i R hRV hRv).1 (hS.2.2.1 i R₁ hR₁V hR₁v).1).2
      ⟨R, hRV, R₁, hR₁V, hRv, hR₁v, rfl, rfl, hst⟩
  have h6 := hS.2.2.2.2.2.1 i R₁ hR₁V hR₁v
  have h10 := hS.2.2.2.2.2.2.2 i R hRV R₁ hR₁V hRv hR₁v hle
  have hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint ((L i).comapSubalgebra R₁) := ⟨A, hLC.1, hS₁A⟩
  obtain ⟨C'', φ, -, hCQ, -, hφu, -⟩ := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.logChartPointHasLogCoord kk p (L i).formField (L i).uniformizerIdeal A _ _ _ _ _ _ _ a₀ hLC _ hS₁A
  obtain ⟨a'', ha'', hU''⟩ := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.monomialDivisorUnitTimesMonomial kk p (L i).formField (L i).uniformizerIdeal _ hpt C'' y hy
  rw [hCQ] at ha''
  obtain ⟨q, hq, rfl⟩ := AddSubmonoid.mem_map.1 ha''
  have huq : Desingularization.LogRegularModels.IsUnitIn ((L i).comapSubalgebra R₁) (y / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) q) := by
    have h2 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_mul_of_subalgebra hU'' (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_inv (hφu q))
    have hne1 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C''.e (φ q) ≠ 0 := Units.ne_zero _
    have hne2 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) q ≠ 0 := Units.ne_zero _
    have : y / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C''.e (φ q) * (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) q / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C''.e (φ q))⁻¹ =
        y / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) q := by field_simp
    exact this ▸ h2
  have hsq : Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c q ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelMonoid_natCast_mul_iff τ₂ c q).1 hq
  have hpwq := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_levelCoordinates_prod_zpow_pow (L₂ i) (L i) c hϖ C.e he₂ he q
  have hxq : (L i).incl (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) q) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) R₁ :=
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_monomials_iff _ _ _).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_mem_monomials_of_forall_mem (L i) C.e he _ _ hmem q hq)
  have hmq1 : (L₂ i).incl ((∏ t, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L₂ i) C.e he₂ t ^ (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c q) t : (L₂ i).formFieldˣ) : (L₂ i).formField) ∈
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials (L₂ i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R₁) :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials_subset_levelMonomials_stratum _ _ ⟨hpwq ▸ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.pow_mem_monomials hxq c, ⟨_, rfl⟩⟩
  have hm1 : m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials (L₂ i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R₁) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials_subset_levelMonomials_stratum _ _ hm
  have hratio : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R₁ (m / (L₂ i).incl ((∏ t, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L₂ i) C.e he₂ t ^ (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c q) t : (L₂ i).formFieldˣ) : (L₂ i).formField)) := by
    have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_mul (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_inv_of_isUnitIn hU) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_pow (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_embedding_of_isUnitIn_comapSubalgebra (L i) R₁ huq) c)
    have hm0 : m ≠ 0 := hm.1.2.1
    have hy0 : (L i).incl y ≠ 0 := hy.2.1 ∘ fun h0 => (L i).incl.injective (by rw [h0, map_zero])
    have hq0 : (L i).incl (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) q) ≠ 0 :=
      (map_ne_zero _).2 (Units.ne_zero _)
    have : ((L i).incl y ^ c / m)⁻¹ * ((L i).incl (y / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) q)) ^ c =
        m / (L₂ i).incl ((∏ t, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L₂ i) C.e he₂ t ^ (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c q) t : (L₂ i).formFieldˣ) : (L₂ i).formField) := by
      rw [← hpwq, map_div₀, div_pow, inv_div]
      show m / (L i).incl y ^ c * ((L i).incl y ^ c / (L i).incl (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) q) ^ c) = _
      rw [div_mul_div_comm, mul_comm ((L i).incl y ^ c), mul_div_mul_right _ _ (pow_ne_zero c hy0)]
      rfl
    rwa [this] at h1
  have hevq := (h6.1 m hm1 _ hmq1).2.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_mono (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_stratum g R₁) hratio)
  have hmqR := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials_subset_levelMonomials_stratum _ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_prod_zpow_mem_monomials (L₂ i) R hRv C he₂ τ₂ hτ₂ _ hsq)
  have hφ : ∀ t ∈ T (cellAt i R₁), ∀ w ∈ t, (c : ℤ) * (ω (cellAt i R₁) w + k) ≤ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powMonomialClass E c q (gm (cellAt i R₁) (cellAt i R) w) := by
    intro t ht w hw
    have := hineq t ht w hw
    rw [hevq, ← h10 _ hmqR w, hcc.2.1 _ hsq] at this
    exact this
  obtain ⟨u, hu, hu0⟩ := hS.1.2.2.2.1 _ _ hle
  have hxQ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponentLift c (E.symm u) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid (fun s a => (c : ℤ) * τ₂ s a) := by
    refine (hQ _).1 fun v hv => ?_
    show 0 ≤ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powMonomialClass E c (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponentLift c (E.symm u)) v
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powMonomialClass_powExponentLift, AddMonoidHom.smul_apply, smul_eq_mul]
    exact mul_nonneg (Int.natCast_nonneg c) (hu v hv)
  have hug : ∀ w, u (gm (cellAt i R₁) (cellAt i R) w) = 0 := by
    intro w
    obtain ⟨a, ha0, ha⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata.isFullDimensional_of_isStrataComplex hS (cellAt i R₁) w
    have h1 : ∀ z ∈ Submodule.span ℤ (Vc (cellAt i R₁) : Set (Fin (r (cellAt i R₁)) → ℤ)),
        u (gm (cellAt i R₁) (cellAt i R) z) = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz => exact ((hu0 _).1 (Finset.mem_image_of_mem _ hz)).2
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
      | smul a x _ hx => rw [map_zsmul, map_zsmul, hx, smul_zero]
    have := h1 _ ha
    rw [map_zsmul, map_zsmul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left ha0
  have hsx : Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponentLift c (E.symm u)) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelMonoid_natCast_mul_iff τ₂ c _).1 hxQ
  have hpwx := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_levelCoordinates_prod_zpow_pow (L₂ i) (L i) c hϖ C.e he₂ he (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponentLift c (E.symm u))
  have hxx : (L i).incl (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponentLift c (E.symm u))) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) R₁ :=
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_monomials_iff _ _ _).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_mem_monomials_of_forall_mem (L i) C.e he _ _ hmem _ hxQ)
  have hmx1 : (L₂ i).incl ((∏ t, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L₂ i) C.e he₂ t ^ (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponentLift c (E.symm u))) t : (L₂ i).formFieldˣ) : (L₂ i).formField) ∈
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials (L₂ i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R₁) :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials_subset_levelMonomials_stratum _ _ ⟨hpwx ▸ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.pow_mem_monomials hxx c, ⟨_, rfl⟩⟩
  have hmxR := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials_subset_levelMonomials_stratum _ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_prod_zpow_mem_monomials (L₂ i) R hRv C he₂ τ₂ hτ₂ _ hsx)
  have hevx : ev i (cellAt i R₁) ((L₂ i).incl ((∏ t, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L₂ i) C.e he₂ t ^ (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponentLift c (E.symm u))) t : (L₂ i).formFieldˣ) :
      (L₂ i).formField)) = 0 := by
    refine AddMonoidHom.ext fun w => ?_
    rw [← h10 _ hmxR w, hcc.2.1 _ hsx, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponent_powExponentLift, map_zsmul, AddEquiv.apply_symm_apply, AddMonoidHom.smul_apply, hug,
      smul_zero, AddMonoidHom.zero_apply]
  have hone : (1 : K i) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials (L₂ i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R₁) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata.one_mem_levelMonomials hm1
  have hev1 : ev i (cellAt i R₁) 1 = 0 := by
    have := (h6.1 1 hone 1 hone).1
    rw [mul_one] at this
    calc ev i (cellAt i R₁) 1 = ev i (cellAt i R₁) 1 + ev i (cellAt i R₁) 1 - ev i (cellAt i R₁) 1 := by abel
      _ = 0 := by rw [← this, sub_self]
  have hUx : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R₁)
      ((L₂ i).incl ((∏ t, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L₂ i) C.e he₂ t ^ (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponentLift c (E.symm u))) t : (L₂ i).formFieldˣ) : (L₂ i).formField)) := by
    have := (h6.1 _ hmx1 1 hone).2.1 (by rw [hevx, hev1])
    rwa [div_one] at this
  have hUx' : Desingularization.LogRegularModels.IsUnitIn ((L i).comapSubalgebra R₁) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponentLift c (E.symm u))) := by
    have h1 : Desingularization.LogRegularModels.IsUnitIn ((L i).comapSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R₁)) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponentLift c (E.symm u)) ^ c) :=
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_of_isUnitIn_embedding (L i) _ (by rw [map_pow]; exact hpwx ▸ hUx)
    have h2 := hunits _ (by
      rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_nsmul]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_mem_monomials_of_forall_mem (L i) C.e he _ _ hmem _ (AddSubmonoid.nsmul_mem _ hxQ c)) h1
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_of_pow (hmem _ hxQ) hc1 h2
  have hc0 : (c : ℤ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  obtain ⟨N, hN⟩ := Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.exists_le_add_mul_of_le_on_face (ωj := fun w => (c : ℤ) * (ω (cellAt i R₁) w + k))
    (ωi := fun w => (c : ℤ) * (ω (cellAt i R) w + k)) (gm (cellAt i R₁) (cellAt i R)) (hO.2.1 (cellAt i R))
    (hO.2.2.2.2.1 _ _ hle) (fun s hs v hv => by rw [hO.2.2.2.2.2.1 _ _ hle s hs v hv]) ((c : ℤ) • u)
    (fun v hv => by rw [AddMonoidHom.smul_apply, smul_eq_mul]; exact mul_nonneg (Int.natCast_nonneg c) (hu v hv))
    (fun v => by rw [hu0 v, AddMonoidHom.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hc0])
    (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powMonomialClass E c q) hφ
  have hqx : q + N • Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponentLift c (E.symm u) ∈ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k := by
    intro t ht w hw
    have := hN t ht w hw
    rw [map_add, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powMonomialClass_powExponentLift, nsmul_eq_mul]
    rw [AddMonoidHom.smul_apply, smul_eq_mul] at this
    push_cast
    simp only [Pi.smul_apply, smul_eq_mul] at *
    linarith
  obtain ⟨f, hfF, hd⟩ := hF _ hqx
  have hdQ := (hQ _).1 hd
  have h1 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) (q + N • Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponentLift c (E.symm u) - f) * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) f =
      Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) q * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponentLift c (E.symm u)) ^ N := by
    rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_add, sub_add_cancel, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_add, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_nsmul]
  have hq0 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) q ≠ 0 := Units.ne_zero _
  have hx0 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponentLift c (E.symm u)) ≠ 0 := Units.ne_zero _
  have heq : y = (y / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) q *
      Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) (q + N • Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponentLift c (E.symm u) - f) *
      (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponentLift c (E.symm u)))⁻¹ ^ N) * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) f := by
    rw [mul_assoc (y / _ * _), mul_comm ((_)⁻¹ ^ N), ← mul_assoc (y / _ * _), mul_assoc (y / _), h1]
    field_simp
    rw [one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero N hx0), mul_one]
  have hcoef : y / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) q *
      Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) (q + N • Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponentLift c (E.symm u) - f) *
      (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponentLift c (E.symm u)))⁻¹ ^ N ∈ (L i).comapSubalgebra R₁ :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ huq.1 (hmem _ hdQ)) (Subalgebra.pow_mem _ hUx'.2.2 N)
  rw [heq]
  have : (y / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) q *
      Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) (q + N • Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponentLift c (E.symm u) - f) *
      (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powExponentLift c (E.symm u)))⁻¹ ^ N) * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) f =
      (⟨_, hcoef⟩ : (L i).comapSubalgebra R₁) • Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) f := by
    rw [Subalgebra.smul_def, smul_eq_mul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, hfF, rfl⟩)
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u
section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem comapSet_monomialWeightIdeal_eq_spanIn_of_isVertical (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    {V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)} {L₂ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)} {n : ℕ} {r : Fin n → ℕ}
    {Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)} {ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ} {le : Fin n → Fin n → Prop}
    {gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)}
    {cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n} {idx : Fin n → Fin h}
    {ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)} {c : ℕ}
    {T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))} {ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ}
    {L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)} {k : ℕ}
    (hS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev) (hO : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω)
    (hk : ∀ j, ∀ s ∈ T j, ∀ w ∈ s, 0 ≤ ω j w + k) (i : Fin h) (hϖ : (L i).ϖ ^ c = (L₂ i).ϖ)
    {R R₁ : Subalgebra g.vE.integer (K i)} (hRV : R ∈ V i) (hRv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hR₁V : R₁ ∈ V i) (hR₁v : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R₁)
    (hP₁ : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver (L i) R₁) (hst : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R₁) (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i) R))
    (he₂ : ∀ a, (C.e a : K i) ∈ Set.range (L₂ i).incl) (he : ∀ a, (C.e a : K i) ∈ Set.range (L i).incl)
    (τ₂ : Fin C.m → Fin C.r → ℤ) (hτ₂ : ∀ s a, g.vE (C.t s a : g.Eb) = g.vE (L₂ i).ϖ ^ τ₂ s a)
    (E : (Fin (C.r + 1) → ℤ) ≃+ ((Fin (r (cellAt i R)) → ℤ) →+ ℤ))
    (hcc : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsCellChart (L₂ i) C.e he₂ τ₂ (Vc (cellAt i R)) (ℓ (cellAt i R)) (ev i (cellAt i R)) E)
    {A : Subalgebra kk (L i).formField} {c' d' : ℕ} {y' : Fin c' → (L i).formField} {W' : Fin d' → (L i).formField} {a₀ : Fin (C.r + 1) → ℤ}
    (hLC : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart (L i).uniformizerIdeal A (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid (fun s a => (c : ℤ) * τ₂ s a)) y' W' a₀)
    (hS₁A : (L i).comapSubalgebra R₁ ∈ Desingularization.LogRegularModels.spec A)
    (hunits : ∀ m ∈ Desingularization.LogRegularModels.monomials (L i).uniformizerIdeal ((L i).comapSubalgebra R₁), Desingularization.LogRegularModels.IsUnitIn ((L i).comapSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R₁)) m →
      Desingularization.LogRegularModels.IsUnitIn ((L i).comapSubalgebra R₁) m)
    (F : Finset (Fin (C.r + 1) → ℤ)) (hFsub : ↑F ⊆ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k)
    (hF : ∀ a ∈ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k, ∃ f ∈ F, a - f ∈ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.dualConeMonoid E c (Vc (cellAt i R))) :
    (L i).comapSet (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R₁) =
      Desingularization.LogRegularModels.spanIn ((L i).comapSubalgebra R₁) {z | ∃ f ∈ F, z = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) f} := by
  have hmem : ∀ b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid (fun s a => (c : ℤ) * τ₂ s a), Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) b ∈ (L i).comapSubalgebra R₁ :=
    fun b hb => Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.FacetFunctionals.laurentMonomial_mem_of_mem hLC hS₁A hb
  set I' := Desingularization.LogRegularModels.spanIn ((L i).comapSubalgebra R₁) {z | ∃ f ∈ F, z = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) f} with hI'
  apply Set.Subset.antisymm
  · have hsub : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R₁ ⊆ (L i).spanImage R₁ I' := by
      simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal, if_pos hR₁v]
      apply Submodule.span_mono
      rintro x ⟨hxM, m, hm, hU, hineq⟩
      obtain ⟨hxMo, y, rfl⟩ := hxM
      exact ⟨y, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_spanIn_laurentMonomial_of_pow_div_isUnitIn p hS hO i hϖ hRV hRv hR₁V hR₁v hst C he₂ he τ₂ hτ₂ E hcc hLC hS₁A hunits F hF y
        ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_monomials_iff _ _ _).1 hxMo) m hm hU hineq, rfl⟩
    have hFF := Desingularization.SemistableReduction.LevelSubrings.faithfullyFlatOverForm_of_linearDisjointSymm Desingularization.SemistableReduction.LevelSubrings.existsFreeBasisStartingWithOne Desingularization.SemistableReduction.LevelSubrings.linearDisjoint_symm kk g (K i) (L i) R₁ (Or.inr ⟨hR₁v, hP₁⟩) I' (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spanIn_spanIn _ _)
    intro x hx
    have : x ∈ (L i).comapSet ((L i).spanImage R₁ I') := hsub hx
    rwa [hFF] at this
  · intro x hx
    show (L i).incl x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R₁
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_mem_comapSet_monomialWeightIdeal hS hO hk i hϖ hRV hRv hR₁V hR₁v hst C he₂ he τ₂ hτ₂ E hcc hmem f (hFsub hf)
    | zero => rw [map_zero]; simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal, if_pos hR₁v]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]; simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal, if_pos hR₁v] at hx hy ⊢; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]; simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal, if_pos hR₁v] at hx ⊢
      exact Submodule.smul_mem _ (⟨(L i).incl a, a.2⟩ : R₁) hx
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

theorem mem_levelMonoid_of_mem_idealExponents {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {L₂ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K}
    {r₀ m r : ℕ} {e : Fin r₀ → Kˣ} {he₂ : ∀ i, (e i : K) ∈ Set.range L₂.incl} {τ₂ : Fin m → Fin r₀ → ℤ}
    {Vc : Finset (Fin r → ℤ)} {ℓ : (Fin r → ℤ) →+ ℤ} {evj : K → ((Fin r → ℤ) →+ ℤ)}
    {E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ)} (hcc : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsCellChart L₂ e he₂ τ₂ Vc ℓ evj E) {c : ℕ}
    {T : Finset (Finset (Fin r → ℤ))} (hT : Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsUnimodularTriangulation Vc ℓ c T) {ω : (Fin r → ℤ) → ℤ} {k : ℕ}
    (hk : ∀ s ∈ T, ∀ w ∈ s, 0 ≤ ω w + k) {f : Fin (r₀ + 1) → ℤ} (hf : f ∈ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.idealExponents E c T ω k) :
    f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid (fun s a => (c : ℤ) * τ₂ s a) := by
  have hnn : ∀ v ∈ Vc, 0 ≤ E (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c f) v :=
    Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.nonneg_of_nonneg_on_cells hT (E (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c f)) fun s hs w hw =>
      le_trans (mul_nonneg (Int.natCast_nonneg c) (hk s hs w hw)) (hf s hs w hw)
  exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelMonoid_natCast_mul_iff τ₂ c f).2 ((hcc.2.2 _).2 hnn)

theorem isUnitIn_left_of_mul {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Subalgebra k K} {a b : K}
    (ha : a ∈ S) (hb : b ∈ S) (h : Desingularization.LogRegularModels.IsUnitIn S (a * b)) : Desingularization.LogRegularModels.IsUnitIn S a := by
  have ha0 : a ≠ 0 := fun h0 => h.2.1 (by rw [h0, zero_mul])
  have hb0 : b ≠ 0 := fun h0 => h.2.1 (by rw [h0, mul_zero])
  refine ⟨ha, ha0, ?_⟩
  have : a⁻¹ = b * (a * b)⁻¹ := by field_simp
  rw [this]; exact S.mul_mem hb h.2.2

theorem spanIn_eq_of_isUnitIn_mem {k K : Type u} [Field k] [Field K] [Algebra k K] (S : Subalgebra k K) {X : Set K} (hX : X ⊆ S)
    {x₀ : K} (hx₀ : x₀ ∈ X) (hU : Desingularization.LogRegularModels.IsUnitIn S x₀) : Desingularization.LogRegularModels.spanIn S X = (S : Set K) := by
  apply Set.Subset.antisymm
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hX hx
    | zero => exact S.zero_mem
    | add x y _ _ hx hy => exact S.add_mem hx hy
    | smul a x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact S.mul_mem a.2 hx
  · intro x hx
    have : x = (⟨x * x₀⁻¹, S.mul_mem hx hU.2.2⟩ : S) • x₀ := by
      rw [Subalgebra.smul_def, smul_eq_mul]; show x = x * x₀⁻¹ * x₀
      rw [mul_assoc, inv_mul_cancel₀ hU.2.1, mul_one]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span hx₀)

theorem isUnitIn_pow_of_isUnitIn_of_field {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Subalgebra k K} {x : K}
    (hx : Desingularization.LogRegularModels.IsUnitIn S x) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn S (x ^ n) :=
  ⟨S.pow_mem hx.1 n, pow_ne_zero n hx.2.1, by rw [← inv_pow]; exact S.pow_mem hx.2.2 n⟩
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
