import Foliation.AllRanks.Local.Splitting.CyclicSlopeAbovePhi

universe u

namespace Foliation.AllRanks.Local.Splitting

open Splitting
open Curves.Local.Derivations Curves.Local.ThickTowers DenseTowers SplittingOperator Statement Matrix Polynomial

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem trace_entrywiseDeriv (D : Derivation k Ω Ω) {n : ℕ} (M : Matrix (Fin n) (Fin n) Ω) : (entrywiseDeriv D M).trace = D M.trace := by
  simp [Matrix.trace, Matrix.diag, entrywiseDeriv, _root_.map_sum]

theorem entrywiseDeriv_smul_one (D : Derivation k Ω Ω) {n : ℕ} (c : Ω) :
    entrywiseDeriv D (c • (1 : Matrix (Fin n) (Fin n) Ω)) = D c • (1 : Matrix (Fin n) (Fin n) Ω) := by
  ext i j; simp only [entrywiseDeriv, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; split_ifs <;> simp

theorem trace_cocycle {A : AlgebroidData k Ω} (M : AlgebroidModule A) (hF : M.IsFlat) (c : Ω) (hc : ∀ j, A.basisAnchor j c = 0) :
    ∀ i j, ∑ m, A.structConst i j m * (c * (M.connMatrix m).trace) = A.basisAnchor i (c * (M.connMatrix j).trace) - A.basisAnchor j (c * (M.connMatrix i).trace) := by
  intro i j
  have h := congrArg Matrix.trace (hF i j)
  rw [Matrix.trace_sum, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub, trace_entrywiseDeriv, trace_entrywiseDeriv,
    Matrix.trace_mul_comm (M.connMatrix j) (M.connMatrix i), add_sub_cancel_right] at h
  simp only [Matrix.trace_smul, smul_eq_mul] at h
  rw [Derivation.leibniz, Derivation.leibniz, hc, hc, smul_zero, smul_zero, add_zero, add_zero, smul_eq_mul,
    smul_eq_mul, ← _root_.mul_sub, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => by ring

theorem twist_flat {A : AlgebroidData k Ω} (M : AlgebroidModule A) (hF : M.IsFlat) (be : Fin A.ρ → Ω)
    (hcoc : ∀ i j, ∑ m, A.structConst i j m * be m = A.basisAnchor i (be j) - A.basisAnchor j (be i)) : (M.twist be).IsFlat := by
  intro a b
  have h := hF a b
  have hc := hcoc a b
  unfold AlgebroidModule.twist
  dsimp only
  rw [entrywiseDeriv_sub', entrywiseDeriv_sub', entrywiseDeriv_smul_one, entrywiseDeriv_smul_one]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_sub, Finset.sum_sub_distrib, smul_smul]
  rw [← h, ← Finset.sum_smul, hc]
  rw [mul_comm (be b) (be a)]
  module

theorem stable_of_twist (D : Derivation k Ω Ω) {n : ℕ} (B : Matrix (Fin n) (Fin n) Ω) (c : Ω)
    (V : Submodule Ω (Fin n → Ω)) (h : IsNablaStable D (B - c • 1) V) : IsNablaStable D B V := by
  intro w hw
  have e : nablaVec D B w = nablaVec D (B - c • 1) w + c • w := by
    ext j; simp [nablaVec, Matrix.vecMul_sub, Matrix.vecMul_smul]; ring
  rw [e]; exact Submodule.add_mem _ (h w hw) (Submodule.smul_mem _ _ hw)

theorem curvature_restrict_stable {d q : ℕ} (DX DY DXY : Derivation k Ω Ω) (E : Matrix (Fin d) (Fin q) Ω)
    (BX BY BXY : Matrix (Fin q) (Fin q) Ω) (GX GY GXY : Matrix (Fin d) (Fin d) Ω)
    (hGX : GX * E = entrywiseDeriv DX E + E * BX) (hGY : GY * E = entrywiseDeriv DY E + E * BY)
    (hGXY : GXY * E = entrywiseDeriv DXY E + E * BXY) (hD : ∀ h, DX (DY h) - DY (DX h) = DXY h)
    (hflat : entrywiseDeriv DX BY - entrywiseDeriv DY BX + BY * BX - BX * BY = BXY) :
    (entrywiseDeriv DX GY - entrywiseDeriv DY GX + GY * GX - GX * GY) * E = GXY * E := by
  have d1 : entrywiseDeriv DX GY * E = entrywiseDeriv DX (entrywiseDeriv DY E) + entrywiseDeriv DX E * BY + E * entrywiseDeriv DX BY - GY * entrywiseDeriv DX E := by
    have h1 := entrywiseDeriv_mul_rect DX GY E
    rw [hGY, entrywiseDeriv_add', entrywiseDeriv_mul_rect] at h1
    rw [eq_sub_iff_add_eq, ← h1, add_assoc]
  have d2 : entrywiseDeriv DY GX * E = entrywiseDeriv DY (entrywiseDeriv DX E) + entrywiseDeriv DY E * BX + E * entrywiseDeriv DY BX - GX * entrywiseDeriv DY E := by
    have h1 := entrywiseDeriv_mul_rect DY GX E
    rw [hGX, entrywiseDeriv_add', entrywiseDeriv_mul_rect] at h1
    rw [eq_sub_iff_add_eq, ← h1, add_assoc]
  have hc := entrywiseDeriv_entrywiseDeriv_comm DX DY DXY hD E
  rw [hGXY]
  calc (entrywiseDeriv DX GY - entrywiseDeriv DY GX + GY * GX - GX * GY) * E
      = entrywiseDeriv DX GY * E - entrywiseDeriv DY GX * E + GY * (GX * E) - GX * (GY * E) := by
        simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
    _ = (entrywiseDeriv DX (entrywiseDeriv DY E) + entrywiseDeriv DX E * BY + E * entrywiseDeriv DX BY - GY * entrywiseDeriv DX E) -
        (entrywiseDeriv DY (entrywiseDeriv DX E) + entrywiseDeriv DY E * BX + E * entrywiseDeriv DY BX - GX * entrywiseDeriv DY E) +
        GY * (entrywiseDeriv DX E + E * BX) - GX * (entrywiseDeriv DY E + E * BY) := by rw [d1, d2, hGX, hGY]
    _ = (entrywiseDeriv DX (entrywiseDeriv DY E) - entrywiseDeriv DY (entrywiseDeriv DX E)) + E * (entrywiseDeriv DX BY - entrywiseDeriv DY BX + BY * BX - BX * BY) +
        ((GY * E) * BX - (entrywiseDeriv DY E + E * BY) * BX) - ((GX * E) * BY - (entrywiseDeriv DX E + E * BX) * BY) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    _ = entrywiseDeriv DXY E + E * BXY := by rw [hGX, hGY, hc, hflat]; abel

theorem cancel_linearIndependent_rows {d q : ℕ} {E : Matrix (Fin d) (Fin q) Ω} (hE : LinearIndependent Ω E)
    {X Y : Matrix (Fin d) (Fin d) Ω} (h : X * E = Y * E) : X = Y := by
  funext i
  have hi : X i ᵥ* E = Y i ᵥ* E := by
    have := congrFun h i
    rw [show (X * E) i = X i ᵥ* E by ext j; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct],
      show (Y * E) i = Y i ᵥ* E by ext j; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]] at this
    exact this
  have h0 : ∑ a, (X i - Y i) a • E a = 0 := by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, ← Matrix.vecMul_eq_sum, hi, sub_self]
  funext a
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hE _ h0 a)

theorem exists_submodule_of_stable {A : AlgebroidData k Ω} (hA : A.IsLieRinehart) (M : AlgebroidModule A) (hF : M.IsFlat) (V : Submodule Ω (Fin M.rank → Ω))
    (hV : ∀ j, IsNablaStable (A.basisAnchor j) (M.connMatrix j) V) :
    ∃ (E : Matrix (Fin (Module.finrank Ω V)) (Fin M.rank) Ω)
      (Bs : Fin A.ρ → Matrix (Fin (Module.finrank Ω V)) (Fin (Module.finrank Ω V)) Ω),
      LinearIndependent Ω E ∧ Submodule.span Ω (Set.range E) = V ∧
      (∀ j, entrywiseDeriv (A.basisAnchor j) E + E * M.connMatrix j = Bs j * E) ∧ AlgebroidModule.IsFlat (⟨Module.finrank Ω V, Bs⟩ : AlgebroidModule A) := by
  classical
  set b := Module.finBasis Ω V with hb
  set E : Matrix (Fin (Module.finrank Ω V)) (Fin M.rank) Ω := fun a => (b a : Fin M.rank → Ω) with hEdef
  have hEind : LinearIndependent Ω E := by
    have := b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
    exact this
  have hEspan : Submodule.span Ω (Set.range E) = V := by
    have e : Set.range E = V.subtype '' Set.range b := by
      ext x; simp [hEdef, Set.mem_range]
    rw [e, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  have hmem : ∀ j a, nablaVec (A.basisAnchor j) (M.connMatrix j) (E a) ∈ V := fun j a => hV j _ (b a).2
  let Bs : Fin A.ρ → Matrix (Fin (Module.finrank Ω V)) (Fin (Module.finrank Ω V)) Ω :=
    fun j a a' => b.repr ⟨nablaVec (A.basisAnchor j) (M.connMatrix j) (E a), hmem j a⟩ a'
  have hsub : ∀ j, entrywiseDeriv (A.basisAnchor j) E + E * M.connMatrix j = Bs j * E := by
    intro j
    ext a l
    have h1 := congrArg (fun v : V => (v : Fin M.rank → Ω) l) (b.sum_repr ⟨nablaVec (A.basisAnchor j) (M.connMatrix j) (E a), hmem j a⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [← nablaVec_row_eq', Matrix.mul_apply]
    rw [← h1]
  refine ⟨E, Bs, hEind, hEspan, hsub, ?_⟩
  intro a c
  apply cancel_linearIndependent_rows hEind
  refine curvature_restrict_stable (A.basisAnchor a) (A.basisAnchor c) (A.anchor (fun m => A.structConst a c m)) E (M.connMatrix a) (M.connMatrix c) (∑ m, A.structConst a c m • M.connMatrix m)
    (Bs a) (Bs c) (∑ m, A.structConst a c m • Bs m) (hsub a).symm (hsub c).symm ?_ ?_ (hF a c)
  · rw [Matrix.sum_mul]
    simp only [Matrix.smul_mul, ← hsub]
    rw [AlgebroidData.anchor, entrywiseDeriv_sum_smul, Matrix.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.mul_smul, smul_add]
  · intro h
    have := congrArg (fun θ : Derivation k Ω Ω => θ h) (hA.basisAnchor_bracket a c)
    simp only [Derivation.commutator_apply] at this
    rw [this]; rfl

end Foliation.AllRanks.Local.Splitting
