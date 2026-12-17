import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgHomExt
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.CubeVariables
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TorusCarriedAndCubeTorusProduct
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
universe u
variable {k : Type u} [Field k]

theorem prod_one_add_X_pow_ne_zero {L : Type u} [Field L] {n m : ℕ} (g : Fin m → Fin n) (a : Fin m → ℕ) :
    (∏ c : Fin m, ((1 : MvPowerSeries (Fin n) L) + X (g c)) ^ a c) ≠ 0 := by
  intro h
  have h1 := congrArg (constantCoeff (R := L) (σ := Fin n)) h
  simp [map_prod] at h1

theorem exists_equiv_expansion_eq_compExpansion_of_isCube (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι]
    (v : ι → B.K) (N : ι → ℕ) (s : ℕ) (e : Fin s ≃ ι) (hc : IsCube A B i v N)
    (τ₁ : PowerSeriesHom k B.K (Fin A.c.tor.N)) (hE1 : IsExtensionFixing i (fun a => v (e a)) A.c.tor.τ τ₁)
    (T : Fin s → PowerSeriesHom k B.K Unit) (hT : ∀ b, IsTorusOfVariable i (fun a => v (e a)) b (T b)) :
    ∃ E : Fin A.c.tor.N ⊕ Fin s ≃ Fin B.c.tor.N, ∀ f, B.c.tor.τ f = rename E (compExpansion τ₁ (iteratedCompExpansionHom hSA s T) f) := by
  classical
  obtain ⟨-, -, hA, hAτ⟩ := A.c.isTor
  obtain ⟨-, -, hB, hBτ⟩ := B.c.isTor
  obtain ⟨σ, hwt⟩ := hc.wt
  refine ⟨cubeVariablesEquiv hA hB σ e, ?_⟩
  have hΘ : ∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.VariableRenaming.renameVars (cubeVariablesEquiv hA hB σ e) (compExpansionHom hSA τ₁ (iteratedCompExpansionHom hSA s T)) f =
      rename (cubeVariablesEquiv hA hB σ e) (compExpansion τ₁ (iteratedCompExpansionHom hSA s T) f) := fun f => by
    rw [Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.VariableRenaming.renameVars_apply, mkHom_apply]
  suffices hsuff : B.c.tor.τ = Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.VariableRenaming.renameVars (cubeVariablesEquiv hA hB σ e) (compExpansionHom hSA τ₁ (iteratedCompExpansionHom hSA s T)) by
    intro f; rw [hsuff, hΘ]
  have : IsDomain (MvPowerSeries (Fin B.c.tor.N) B.K) := NoZeroDivisors.to_isDomain _
  have hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range (fun a => v (e a))) = ⊤ := by
    rw [show Set.range (fun a => v (e a)) = Set.range v from e.surjective.range_comp v]; exact hc.gen
  refine hPowerSeriesHomExtensionLaws.algHom_ext_of_range_algebraMap_subset _ _ _ (adjoin_image_homogeneous_union_range_eq_top A.F.G i _ hgen) ?_ (fun c => Or.inl ⟨algebraMap k _ c,
    Set.mem_iUnion.2 ⟨0, by rw [Algebra.algebraMap_eq_smul_one]; exact (A.F.G.pc 0).smul_mem c A.F.G.one⟩,
      i.commutes c⟩)
  rintro _ (⟨y, hy, rfl⟩ | ⟨b, rfl⟩)
  · obtain ⟨l, hyl⟩ := Set.mem_iUnion.1 hy
    rw [hΘ]
    have h2 : iteratedCompExpansionHom hSA s T (i y) = C (i y) := productHom_eq_C_of_forall_eq_C hSA s T (i y) fun b => (hT b).1 y
    have h1 : τ₁ (i y) = MvPowerSeries.map (i : A.K →+* B.K) (A.c.tor.τ y) := by
      ext d; rw [hE1.1, coeff_map]; rfl
    rw [Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced.compExpansion_of_eq_C τ₁ _ _ h2, h1]
    have hw : i y ∈ B.F.G.pc (fun c => Sum.elim l (0 : ι → ℤ) (σ c)) := by
      have := hwt l 0 y hyl; simpa using this
    have eB := hBτ _ (i y) hw
    have eA := congrArg (fun F => rename (cubeVariablesEquiv hA hB σ e)
      (rename (Function.Embedding.inl : Fin A.c.tor.N ↪ Fin A.c.tor.N ⊕ Fin s)
        (MvPowerSeries.map (i : A.K →+* B.K) F)))
      (hAτ l y hyl)
    simp only [map_mul, map_prod, map_pow, map_add, map_one, map_X, map_C, rename_X, rename_C,
      Function.Embedding.inl_apply] at eA
    have p1 := prod_one_add_X_pow_eq_mul_cubeVariablesEquiv (K := B.K) hA hB σ e (fun z => (-z).toNat) l 0
    have p2 := prod_one_add_X_pow_eq_mul_cubeVariablesEquiv (K := B.K) hA hB σ e (fun z => z.toNat) l 0
    simp only [Pi.zero_apply, neg_zero, Int.toNat_zero, pow_zero, Finset.prod_const_one, mul_one] at p1 p2
    rw [p1, p2] at eB
    exact mul_right_cancel₀ (prod_one_add_X_pow_ne_zero _ _) (eB.trans eA.symm)
  · show B.c.tor.τ (v (e b)) = _
    rw [hΘ]
    have h2 : iteratedCompExpansionHom hSA s T (v (e b)) = C (v (e b)) * (1 + X b) := by
      refine productHom_eq_C_mul_one_add_X hSA s T _ b ?_ fun b' hb' => ?_
      · have := (hT b).2 b; simpa using this
      · have := (hT b').2 b; rwa [if_neg (fun h => hb' h.symm)] at this
    have h1 : τ₁ (v (e b)) = C (v (e b)) := hE1.2 b
    rw [Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced.compExpansion_of_forall_coeff_eq_C τ₁ _ _ (fun d => by rw [h2]; exact apply_coeff_C_mul_one_add_X_eq_C τ₁ h1 b d), h2]
    simp only [map_mul, map_add, map_one, rename_C, rename_X, Function.Embedding.inr_apply]
    have hprod : (∏ a, v a ^ ((Pi.single (e b) (1 : ℤ) : ι → ℤ) a : ℤ)) = v (e b) := by
      rw [Finset.prod_eq_single (e b) (fun a _ ha => by rw [Pi.single_eq_of_ne ha, zpow_zero]) (by simp)]
      simp
    have hw : v (e b) ∈ B.F.G.pc
        (fun c => Sum.elim (0 : Fin A.j → ℤ) (Pi.single (e b) (1 : ℤ)) (σ c)) := by
      have := hwt 0 (Pi.single (e b) (1 : ℤ)) 1 A.F.G.one
      rwa [map_one, one_mul, hprod] at this
    have eB := hBτ _ _ hw
    have hm : ∀ b', (Pi.single (e b) (1 : ℤ) : ι → ℤ) (e b') = if b' = b then 1 else 0 := by
      intro b'
      by_cases h : b' = b
      · subst h; simp
      · rw [if_neg h, Pi.single_eq_of_ne (fun h' => h (e.injective h'))]
    have p1 := prod_one_add_X_pow_eq_mul_cubeVariablesEquiv (K := B.K) hA hB σ e (fun z => (-z).toNat) 0 (Pi.single (e b) (1 : ℤ))
    have p2 := prod_one_add_X_pow_eq_mul_cubeVariablesEquiv (K := B.K) hA hB σ e (fun z => z.toNat) 0 (Pi.single (e b) (1 : ℤ))
    simp only [Pi.zero_apply, neg_zero, Int.toNat_zero, pow_zero, Finset.prod_const_one, one_mul,
      hm] at p1 p2
    rw [p1, p2] at eB
    have q1 : (∏ b' : Fin s, ((1 : MvPowerSeries (Fin B.c.tor.N) B.K) +
        X (cubeVariablesEquiv hA hB σ e (Sum.inr b'))) ^ (-(if b' = b then (1 : ℤ) else 0)).toNat) = 1 :=
      Finset.prod_eq_one fun b' _ => by split_ifs <;> simp
    have q2 : (∏ b' : Fin s, ((1 : MvPowerSeries (Fin B.c.tor.N) B.K) +
        X (cubeVariablesEquiv hA hB σ e (Sum.inr b'))) ^ (if b' = b then (1 : ℤ) else 0).toNat) =
        1 + X (cubeVariablesEquiv hA hB σ e (Sum.inr b)) := by
      rw [Finset.prod_eq_single b (fun b' _ hb' => by rw [if_neg hb']; simp) (by simp)]
      simp
    rw [q1, q2, mul_one] at eB
    exact eB

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TorusCarriedAndCubeTorusProduct
