import Foliation.Curves.Local.Derivations.ChartRingRegularity

namespace Foliation.Curves.Local.Derivations

universe u

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

namespace TowerChart
variable (c : TowerChart F T)

noncomputable def algebraicOverR (j : ℕ) : IntermediateField k Ω where
  carrier := {a | IsAlgebraic (c.stageRing j) a}
  mul_mem' := fun ha hb => ha.mul hb
  add_mem' := fun ha hb => ha.add hb
  algebraMap_mem' := fun x => isAlgebraic_algebraMap (⟨algebraMap k Ω x, (c.stageRing j).algebraMap_mem x⟩ : c.stageRing j)
  inv_mem' := fun x hx => IsAlgebraic.inv_iff.2 hx

theorem mem_algebraicOverR {j : ℕ} {a : Ω} : a ∈ c.algebraicOverR j ↔ IsAlgebraic (c.stageRing j) a := Iff.rfl

theorem mem_algebraicOverR_of_mem_R (j : ℕ) {a : Ω} (ha : a ∈ c.stageRing j) : a ∈ c.algebraicOverR j :=
  isAlgebraic_algebraMap (⟨a, ha⟩ : c.stageRing j)

theorem relAlgClosure_le_algebraicOverR (j : ℕ) {X : IntermediateField k Ω} (hX : X ≤ c.algebraicOverR j) :
    relAlgClosure X ≤ c.algebraicOverR j := by
  intro a ha
  rw [mem_relAlgClosure_iff] at ha
  have hint : IsIntegral (c.algebraicOverR j) a := isIntegral_of_intermediateField_le hX ha
  set AF := c.algebraicOverR j
  have hle : (c.stageRing j) ≤ AF.toSubalgebra := fun x hx => c.mem_algebraicOverR_of_mem_R j hx
  letI : Algebra (c.stageRing j) AF := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower (c.stageRing j) AF Ω := IsScalarTower.of_algebraMap_eq fun x => rfl
  haveI : Algebra.IsAlgebraic (c.stageRing j) AF := ⟨fun x => by
    have hx : IsAlgebraic (c.stageRing j) ((x : AF) : Ω) := x.2
    exact (isAlgebraic_algebraMap_iff (A := Ω) (algebraMap AF Ω).injective).1 hx⟩
  exact (hint.isAlgebraic).restrictScalars (c.stageRing j)

theorem xpow_mem_algebraicOverR_of_mem_Lat (hF : F.IsMonomialFrame) (hb : c.toBaseChart.IsBaseChart) (j : ℕ) {γ : ℝ}
    (hγ : γ ∈ c.lattice) : F.valuePow γ ∈ c.algebraicOverR j := by
  obtain ⟨N, P, hP, hPe⟩ := c.exists_mul_xpow_eq_monomialProd_pow hF hb hγ
  have hPne : P ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hPe
    exact pow_ne_zero N (c.monomialProd_ne_zero hF hb) hPe.symm
  have : F.valuePow γ = c.monomialProd ^ N * P⁻¹ := by
    rw [← hPe]; field_simp
  rw [this]
  exact (c.algebraicOverR j).mul_mem (pow_mem (c.mem_algebraicOverR_of_mem_R j (c.monomialProd_mem_R j)) N)
    ((c.algebraicOverR j).inv_mem (c.mem_algebraicOverR_of_mem_R j (hP j)))

theorem mem_algebraicOverR_of_mem_Rx (hF : F.IsMonomialFrame) (hb : c.toBaseChart.IsBaseChart) {i j : ℕ} (hij : i ≤ j) {a : Ω}
    (ha : a ∈ c.ringLocalizedMonomial i) : a ∈ c.algebraicOverR j := by
  obtain ⟨n, hn⟩ := ha
  have hne : c.monomialProd ^ n ≠ 0 := pow_ne_zero n (c.monomialProd_ne_zero hF hb)
  have : a = (c.monomialProd ^ n)⁻¹ * (c.monomialProd ^ n * a) := by field_simp
  rw [this]
  exact (c.algebraicOverR j).mul_mem ((c.algebraicOverR j).inv_mem (pow_mem
    (c.mem_algebraicOverR_of_mem_R j (c.monomialProd_mem_R j)) n)) (c.mem_algebraicOverR_of_mem_R j (c.R_mono hij hn))

theorem yy_eq_a_add_xpow_mul_u (hF : F.IsMonomialFrame) (hc : c.IsTowerChart) (p : T.Index) :
    T.elemAt p = c.center p + F.valuePow (c.radius p) * c.normalizedCoord p := by
  have hne : F.valuePow (c.radius p) ≠ 0 :=
    hF.valuePow_ne_zero _ (BaseChart.lat_le_divisibleValueGroup hc.isBaseChart (hc.radius_mem_lattice p))
  simp only [normalizedCoord]; field_simp; ring

theorem yy_mem_algebraicOverR (hF : F.IsMonomialFrame) (hc : c.IsTowerChart) {j : ℕ} (p : T.Index) (hp : p.1.val < j) :
    T.elemAt p ∈ c.algebraicOverR j := by
  rw [c.yy_eq_a_add_xpow_mul_u hF hc p]
  exact (c.algebraicOverR j).add_mem (c.mem_algebraicOverR_of_mem_Rx hF hc.isBaseChart hp.le (hc.center_mem p))
    ((c.algebraicOverR j).mul_mem (c.xpow_mem_algebraicOverR_of_mem_Lat hF hc.isBaseChart j (hc.radius_mem_lattice p))
      (c.mem_algebraicOverR_of_mem_R j (c.u_mem_R p hp)))

theorem L_le_algebraicOverR (hF : F.IsMonomialFrame) (hc : c.IsTowerChart) (j : ℕ) : ∀ i ≤ j, T.stageField F i ≤ c.algebraicOverR j := by
  intro i
  induction i with
  | zero =>
    intro _
    apply c.relAlgClosure_le_algebraicOverR j
    unfold frameField
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨t, rfl⟩)
    · rw [← hF.valuePow_valueCoord i]
      exact c.xpow_mem_algebraicOverR_of_mem_Lat hF hc.isBaseChart j (hc.isBaseChart.addValReal_valueCoord_mem_lattice i)
    · refine c.mem_algebraicOverR_of_mem_R j (c.kap_subset_R j ?_)
      obtain ⟨S, hS⟩ := hc.isBaseChart.residueField_fg
      show F.residueCoord t ∈ c.toBaseChart.residueField
      rw [hS]
      exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨t, rfl⟩)
  | succ i ih =>
    intro hi
    by_cases hiJ : i < T.numBlocks
    · rw [T.L_succ_of_lt F hiJ]
      apply c.relAlgClosure_le_algebraicOverR j
      rw [IntermediateField.adjoin_le_iff]
      rintro x (hx | ⟨t, rfl⟩)
      · exact ih (by omega) hx
      · exact c.yy_mem_algebraicOverR hF hc ⟨⟨i, hiJ⟩, t⟩ (by simp; omega)
    · rw [T.L_succ_of_not_lt F hiJ]; exact ih (by omega)

theorem isAlgebraic_R_of_mem_L (hF : F.IsMonomialFrame) (hc : c.IsTowerChart) (j : ℕ) :
    ∀ a ∈ T.stageField F j, IsAlgebraic (c.stageRing j) a := fun a ha => c.L_le_algebraicOverR hF hc j j le_rfl ha

theorem exists_yy_eq_div (hF : F.IsMonomialFrame) (hc : c.IsTowerChart) (j : ℕ) (p : T.Index) (hp : p.1.val < j) :
    ∃ s ∈ c.stageRing j, ∃ s' ∈ c.stageRing j, s' ≠ 0 ∧ T.elemAt p = s / s' := by
  obtain ⟨N, P, hP, hPe⟩ := c.exists_mul_xpow_eq_monomialProd_pow hF hc.isBaseChart (hc.radius_mem_lattice p)
  obtain ⟨n, hn⟩ := hc.center_mem p
  have hPne : P ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hPe
    exact pow_ne_zero N (c.monomialProd_ne_zero hF hc.isBaseChart) hPe.symm
  have hxn : c.monomialProd ^ n ≠ 0 := pow_ne_zero n (c.monomialProd_ne_zero hF hc.isBaseChart)
  refine ⟨P * (c.monomialProd ^ n * c.center p) + c.monomialProd ^ n * c.monomialProd ^ N * c.normalizedCoord p, ?_,
    c.monomialProd ^ n * P, ?_, mul_ne_zero hxn hPne, ?_⟩
  · exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (hP j) (c.R_mono hp.le hn))
      (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (c.monomialProd_mem_R j) _)
        (Subalgebra.pow_mem _ (c.monomialProd_mem_R j) _)) (c.u_mem_R p hp))
  · exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (c.monomialProd_mem_R j) _) (hP j)
  · rw [eq_div_iff (mul_ne_zero hxn hPne), c.yy_eq_a_add_xpow_mul_u hF hc p, ← hPe]
    ring

end TowerChart

end

end Foliation.Curves.Local.Derivations
