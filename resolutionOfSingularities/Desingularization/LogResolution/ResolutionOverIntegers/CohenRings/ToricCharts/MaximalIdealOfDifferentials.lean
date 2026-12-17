import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MonoidFaceProjection
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.PBasisDerivations.PBasisKaehlerDifferential
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricChartCriterion
open IsLocalRing KaehlerDifferential TensorProduct

universe u

variable {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]

theorem mem_maximalIdeal_sq_of_tmul_D_eq_zero (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B] (x : B) (hx : x ∈ maximalIdeal B)
    (h0 : ((1 : ResidueField B) ⊗ₜ[B] D ℤ B x : ResidueField B ⊗[B] Ω[B⁄ℤ]) = 0) : x ∈ maximalIdeal B ^ 2 := by
  apply cotangentSpaceToKaehlerInjective.{u} p B x hx
  have h1 := congrArg ((KaehlerDifferential.map ℤ (ZMod p) B B).lTensor (ResidueField B)) h0
  rw [LinearMap.lTensor_tmul, map_zero, KaehlerDifferential.map_D] at h1
  exact h1

theorem tmul_D_mul (a x : B) : ((1 : ResidueField B) ⊗ₜ[B] D ℤ B (a * x) : ResidueField B ⊗[B] Ω[B⁄ℤ]) =
    residue B a • ((1 : ResidueField B) ⊗ₜ[B] D ℤ B x) + residue B x • ((1 : ResidueField B) ⊗ₜ[B] D ℤ B a) := by
  rw [Derivation.leibniz, tmul_add, tmul_smul, tmul_smul]
  rw [← algebraMap_smul (ResidueField B) a, ← algebraMap_smul (ResidueField B) x]
  rfl

theorem maximalIdeal_le_of_le_sup_sq (I : Ideal B) (h : maximalIdeal B ≤ I ⊔ maximalIdeal B ^ 2) : maximalIdeal B ≤ I := by
  have hfg : (maximalIdeal B).FG := IsNoetherian.noetherian _
  have hjac : maximalIdeal B ≤ (⊥ : Ideal B).jacobson := (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg hjac ?_
  rwa [Ideal.smul_eq_mul, ← pow_two]

theorem exists_span_eq_maximalIdeal_of_span_D_eq_top (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B] [CharP (ResidueField B) p] {N d : ℕ} (w : Fin N → B)
    (hw : Submodule.span B (Set.range fun j => D ℤ B (w j)) = ⊤) (b : Fin d → ResidueField B)
    (hb : IsPBasisOfRing p b) :
    ∃ (n : ℕ) (x : Fin n → B), n + d ≤ N ∧ Ideal.span (Set.range x) = maximalIdeal B := by
  classical
  let ψ : ResidueField B ⊗[B] Ω[B⁄ℤ] →ₗ[ResidueField B] Ω[ResidueField B⁄ℤ] :=
    KaehlerDifferential.mapBaseChange ℤ B (ResidueField B)
  have hψ : Function.Surjective ψ := KaehlerDifferential.mapBaseChange_surjective ℤ B (ResidueField B)
    residue_surjective
  have hex := KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange ℤ B (ResidueField B) residue_surjective
  have key : ∀ ω ∈ Submodule.span B (Set.range fun j => D ℤ B (w j)),
      ((1 : ResidueField B) ⊗ₜ[B] ω : ResidueField B ⊗[B] Ω[B⁄ℤ]) ∈ Submodule.span (ResidueField B)
        (Set.range fun j => ((1 : ResidueField B) ⊗ₜ[B] D ℤ B (w j) : ResidueField B ⊗[B] Ω[B⁄ℤ])) := by
    intro ω hω
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact Submodule.subset_span ⟨j, rfl⟩
    | zero => rw [tmul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [tmul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [tmul_smul, ← algebraMap_smul (ResidueField B) c]
      exact Submodule.smul_mem _ _ hx
  have hV : Submodule.span (ResidueField B)
      (Set.range fun j => ((1 : ResidueField B) ⊗ₜ[B] D ℤ B (w j) : ResidueField B ⊗[B] Ω[B⁄ℤ])) = ⊤ := by
    rw [eq_top_iff]
    intro v hv
    clear hv
    induction v using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | add v v' hv hv' => exact Submodule.add_mem _ hv hv'
    | tmul a ω =>
      have : a ⊗ₜ[B] ω = a • ((1 : ResidueField B) ⊗ₜ[B] ω) := by rw [smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ a (key ω (hw ▸ Submodule.mem_top))
  have hfin : Module.Finite (ResidueField B) (ResidueField B ⊗[B] Ω[B⁄ℤ]) :=
    ⟨hV ▸ Submodule.fg_span (Set.finite_range _)⟩
  have hVle : Module.finrank (ResidueField B) (ResidueField B ⊗[B] Ω[B⁄ℤ]) ≤ N := by
    have h := finrank_range_le_card (R := ResidueField B)
      (fun j => ((1 : ResidueField B) ⊗ₜ[B] D ℤ B (w j) : ResidueField B ⊗[B] Ω[B⁄ℤ]))
    rw [Set.finrank, hV, finrank_top, Fintype.card_fin] at h
    exact h
  obtain ⟨bb, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedTaylorPresentation.PBasisKaehler.exists_basis_kaehlerDifferential_of_isPBasisOfRing p b hb
  have hΩk : Module.finrank (ResidueField B) Ω[ResidueField B⁄ℤ] = d :=
    (Module.finrank_eq_card_basis bb).trans (Fintype.card_fin d)
  have hrk := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.2 hψ, finrank_top, hΩk] at hrk
  have hn : Module.finrank (ResidueField B) (LinearMap.ker ψ) + d ≤ N := by omega
  let bK := Module.finBasis (ResidueField B) (LinearMap.ker ψ)
  have hlift : ∀ v ∈ LinearMap.ker ψ, ∃ x ∈ maximalIdeal B, ((1 : ResidueField B) ⊗ₜ[B] D ℤ B x) = v := by
    intro v hv
    obtain ⟨c, hc⟩ := (hex v).1 hv
    obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.toCotangent_surjective _ c
    refine ⟨x, ?_, ?_⟩
    · have hk : RingHom.ker (algebraMap B (ResidueField B)) = maximalIdeal B := ker_residue
      rw [← hk]; exact hx
    · rw [← hc, kerCotangentToTensor_toCotangent]
  choose x hxm hxv using fun i => hlift (bK i) (bK i).2
  refine ⟨_, x, hn, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hxm i
  · apply maximalIdeal_le_of_le_sup_sq
    intro y hy
    have hyk : ((1 : ResidueField B) ⊗ₜ[B] D ℤ B y) ∈ LinearMap.ker ψ := by
      rw [LinearMap.mem_ker]
      show KaehlerDifferential.mapBaseChange ℤ B (ResidueField B) (1 ⊗ₜ D ℤ B y) = 0
      rw [mapBaseChange_tmul, one_smul, map_D]
      have h0 : algebraMap B (ResidueField B) y = 0 := (residue_eq_zero_iff y).2 hy
      rw [h0, map_zero]
    let yy : LinearMap.ker ψ := ⟨_, hyk⟩
    choose c hc using fun i => residue_surjective (R := B) (bK.repr yy i)
    have hsm : (∑ i, c i * x i) ∈ maximalIdeal B :=
      Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hxm i)
    have hs : (∑ i, c i * x i) ∈ Ideal.span (Set.range x) :=
      Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have hts : ((1 : ResidueField B) ⊗ₜ[B] D ℤ B (∑ i, c i * x i)) =
        ∑ i, bK.repr yy i • ((bK i : LinearMap.ker ψ) : ResidueField B ⊗[B] Ω[B⁄ℤ]) := by
      rw [map_sum, tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tmul_D_mul, (residue_eq_zero_iff _).2 (hxm i), zero_smul, add_zero, hc i, hxv i]
    have hyy : ((1 : ResidueField B) ⊗ₜ[B] D ℤ B y) =
        ∑ i, bK.repr yy i • ((bK i : LinearMap.ker ψ) : ResidueField B ⊗[B] Ω[B⁄ℤ]) := by
      have h1 := congrArg Subtype.val (bK.sum_repr yy)
      rw [Submodule.coe_sum] at h1
      simp only [Submodule.coe_smul] at h1
      rw [h1]
    have h0 : ((1 : ResidueField B) ⊗ₜ[B] D ℤ B (y - ∑ i, c i * x i)) = 0 := by
      rw [map_sub, tmul_sub, hts, hyy, sub_self]
    have hsq := mem_maximalIdeal_sq_of_tmul_D_eq_zero p (y - ∑ i, c i * x i) (sub_mem hy hsm) h0
    have hy' : y = (∑ i, c i * x i) + (y - ∑ i, c i * x i) := by abel
    rw [hy']
    exact Submodule.add_mem_sup hs hsq

end ToricChartCriterion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
