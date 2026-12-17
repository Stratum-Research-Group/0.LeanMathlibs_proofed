import Desingularization.SemistableReduction.LevelModels.RationalCones.RationalConeNonneg
import Desingularization.CommutativeAlgebra.FarkasWeyl

namespace Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata

open Desingularization.SemistableReduction.KnudsenMumfordWaterman

theorem ratExtendForm_sum_smul {r : ℕ} {ι : Type*} (f : (Fin r → ℤ) →+ ℤ) (S : Finset ι) (g : ι → Fin r → ℤ) (β : ι → ℚ) :
    Desingularization.SemistableReduction.RationalConeComplexes.ratExtendForm f (∑ j ∈ S, β j • (fun i => ((g j) i : ℚ))) = ∑ j ∈ S, β j * (f (g j) : ℚ) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  exact Desingularization.SemistableReduction.RationalConeComplexes.ratExtendForm_toRatVec f (g j)

theorem exists_convex_combination_maximalConeForms_le {r : ℕ} {Vc : Finset (Fin r → ℤ)} {ℓ : (Fin r → ℤ) →+ ℤ} {c : ℕ}
    {T : Finset (Finset (Fin r → ℤ))} {ω : (Fin r → ℤ) → ℤ} (h : IsUnimodularTriangulation Vc ℓ c T)
    (hω : IsStrictlyConcaveOn T ω) (a : (Fin r → ℤ) →+ ℤ) (ha : ∀ t ∈ T, ∀ w ∈ t, ω w ≤ a w) :
    ∃ (M : ℕ) (s : Fin M → Finset (Fin r → ℤ)) (m : Fin M → (Fin r → ℤ) →+ ℤ) (w : Fin M → ℚ),
      (∀ i, s i ∈ T ∧ (∀ t ∈ T, s i ⊆ t → t = s i) ∧ (∀ v ∈ s i, m i v = ω v) ∧
        ∀ t ∈ T, ∀ v ∈ t, v ∉ s i → ω v < m i v) ∧
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ v ∈ Vc, ∑ i, w i * (m i v : ℚ) ≤ (a v : ℚ) := by
  classical
  set Mx := T.filter (fun s => ∀ t ∈ T, s ⊆ t → t = s) with hMxdef
  have hω' : ∀ s ∈ Mx, ∃ m : (Fin r → ℤ) →+ ℤ, (∀ v ∈ s, m v = ω v) ∧
      ∀ t ∈ T, ∀ v ∈ t, v ∉ s → ω v < m v := fun s hs =>
    hω s (Finset.mem_filter.1 hs).1 (Finset.mem_filter.1 hs).2
  choose! mf hmf1 hmf2 using hω'
  set k := Vc.card
  set M := Mx.card
  let vv : Fin k → (Fin r → ℤ) := fun j => (Vc.equivFin.symm j).1
  let ss : Fin M → Finset (Fin r → ℤ) := fun i => (Mx.equivFin.symm i).1
  have hss : ∀ i, ss i ∈ Mx := fun i => (Mx.equivFin.symm i).2
  let P : Fin k → (Fin (k+1) → ℚ) →ₗ[ℚ] ℚ := fun j => LinearMap.proj (Fin.castSucc j)
  let Z : (Fin (k+1) → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj (Fin.last k)
  let φ : Fin (k+M) → (Fin (k+1) → ℚ) →ₗ[ℚ] ℚ :=
    Fin.addCases P (fun i => ∑ j, ((mf (ss i) (vv j) : ℤ) : ℚ) • P j - Z)
  let u : (Fin (k+1) → ℚ) →ₗ[ℚ] ℚ := ∑ j, ((a (vv j) : ℤ) : ℚ) • P j - Z
  have hconv : ∀ (y : Fin k → ℚ), ∑ v ∈ Vc, (if hv : v ∈ Vc then y (Vc.equivFin ⟨v, hv⟩) else 0) •
      (fun i => (v i : ℚ)) = ∑ j, y j • (fun i => ((vv j) i : ℚ)) := by
    intro y
    rw [← Finset.sum_coe_sort Vc, ← Equiv.sum_comp Vc.equivFin.symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [vv]
  obtain ⟨cf, hcf0, hu⟩ := Desingularization.CommutativeAlgebraAndCones.RationalCones.farkasLemma (k+1) (k+M) φ u (by
    intro x hx
    have hy : ∀ j, 0 ≤ x (Fin.castSucc j) := fun j => by simpa [φ, P] using hx (Fin.castAdd M j)
    have hz : ∀ i, x (Fin.last k) ≤ ∑ j, ((mf (ss i) (vv j) : ℤ) : ℚ) * x (Fin.castSucc j) := fun i => by
      have := hx (Fin.natAdd k i)
      simp [φ, P, Z] at this
      linarith
    set y : Fin k → ℚ := fun j => x (Fin.castSucc j) with hydef
    have hp : (∑ j, y j • (fun i => ((vv j) i : ℚ))) ∈ rationalCone Vc :=
      ⟨fun v => if hv : v ∈ Vc then y (Vc.equivFin ⟨v, hv⟩) else 0,
        fun v => by by_cases hv : v ∈ Vc <;> simp [hv, y, hy], (hconv y).symm⟩
    obtain ⟨s', hs', hps'⟩ := h.2.2.1 _ hp
    obtain ⟨s'', hs'', hss'', hmax''⟩ := exists_maximal_superset_mem T hs'
    obtain ⟨β, hβ, hpβ⟩ := rationalCone_mono hss'' hps'
    have hM : s'' ∈ Mx := Finset.mem_filter.2 ⟨hs'', hmax''⟩
    have e1 := ratExtendForm_sum_smul a Finset.univ vv y
    have e2 := ratExtendForm_sum_smul (mf s'') Finset.univ vv y
    rw [hpβ, ratExtendForm_sum_smul] at e1 e2
    have hge : ∑ w ∈ s'', β w * (mf s'' w : ℚ) ≤ ∑ w ∈ s'', β w * (a w : ℚ) :=
      Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
        (by rw [hmf1 s'' hM w hw]; exact_mod_cast ha s'' hs'' w hw) (hβ w)
    have hz' := hz (Mx.equivFin ⟨s'', hM⟩)
    have hssi : ss (Mx.equivFin ⟨s'', hM⟩) = s'' := by simp [ss]
    rw [hssi] at hz'
    have c1 : ∑ j, y j * (a (vv j) : ℚ) = ∑ j, (a (vv j) : ℚ) * x (Fin.castSucc j) :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    have c2 : ∑ j, y j * (mf s'' (vv j) : ℚ) = ∑ j, (mf s'' (vv j) : ℚ) * x (Fin.castSucc j) :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp [u, P, Z]
    linarith)
  refine ⟨M, ss, fun i => mf (ss i), fun i => cf (Fin.natAdd k i), fun i => ?_, fun i => hcf0 _, ?_, ?_⟩
  · have := Finset.mem_filter.1 (hss i)
    exact ⟨this.1, this.2, hmf1 _ (hss i), hmf2 _ (hss i)⟩
  · have e := LinearMap.congr_fun hu (Pi.single (Fin.last k) 1)
    simp [u, φ, P, Z, Fin.sum_univ_add] at e
    linarith
  · intro v hv
    have e := LinearMap.congr_fun hu (Pi.single (Fin.castSucc (Vc.equivFin ⟨v, hv⟩)) 1)
    simp [u, φ, P, Z, Fin.sum_univ_add, Pi.single_apply, vv] at e
    linarith [hcf0 (Fin.castAdd M (Vc.equivFin ⟨v, hv⟩))]

theorem exists_nat_weighted_maximalConeForms_le {r : ℕ} {Vc : Finset (Fin r → ℤ)} {ℓ : (Fin r → ℤ) →+ ℤ} {c : ℕ}
    {T : Finset (Finset (Fin r → ℤ))} {ω : (Fin r → ℤ) → ℤ} (h : IsUnimodularTriangulation Vc ℓ c T)
    (hω : IsStrictlyConcaveOn T ω) (a : (Fin r → ℤ) →+ ℤ) (ha : ∀ t ∈ T, ∀ w ∈ t, ω w ≤ a w) :
    ∃ (M N : ℕ) (s : Fin M → Finset (Fin r → ℤ)) (m : Fin M → (Fin r → ℤ) →+ ℤ) (w : Fin M → ℕ), 0 < N ∧
      (∀ i, s i ∈ T ∧ (∀ t ∈ T, s i ⊆ t → t = s i) ∧ (∀ v ∈ s i, m i v = ω v) ∧
        ∀ t ∈ T, ∀ v ∈ t, v ∉ s i → ω v < m i v) ∧
      ∑ i, w i = N ∧ ∀ v ∈ Vc, ∑ i, (w i : ℤ) * m i v ≤ (N : ℤ) * a v := by
  classical
  obtain ⟨M, s, m, q, hs, hq0, hq1, hqv⟩ := exists_convex_combination_maximalConeForms_le h hω a ha
  set D : ℕ := ∏ i, (q i).den with hDdef
  have hD : 0 < D := Finset.prod_pos fun i _ => Nat.pos_of_ne_zero (q i).den_nz
  have hint : ∀ i, ∃ n : ℕ, (n : ℚ) = q i * D := by
    intro i
    have hnum : 0 ≤ (q i).num := Rat.num_nonneg.2 (hq0 i)
    have hpos : 0 ≤ (q i).num * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ) :=
      mul_nonneg hnum (Finset.prod_nonneg fun _ _ => by positivity)
    refine ⟨((q i).num * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ)).toNat, ?_⟩
    have e : ((((q i).num * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ)).toNat : ℕ) : ℚ) =
        (((q i).num * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ) : ℤ) : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hpos
    rw [e, hDdef, Nat.cast_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← mul_assoc,
      Rat.mul_den_eq_num]
    push_cast
    rfl
  choose w hw using hint
  refine ⟨M, D, s, m, w, hD, hs, ?_, ?_⟩
  · have : ((∑ i, w i : ℕ) : ℚ) = D := by
      push_cast
      simp_rw [hw]
      rw [← Finset.sum_mul, hq1, one_mul]
    exact_mod_cast this
  · intro v hv
    have h1 := hqv v hv
    have h2 : ((∑ i, (w i : ℤ) * m i v : ℤ) : ℚ) ≤ (((D : ℤ) * a v : ℤ) : ℚ) := by
      push_cast
      simp_rw [hw]
      calc ∑ i, q i * (D : ℚ) * (m i v : ℚ) = (D : ℚ) * ∑ i, q i * (m i v : ℚ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ (D : ℚ) * (a v : ℚ) := mul_le_mul_of_nonneg_left h1 (by positivity)
    exact_mod_cast h2

end Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata
