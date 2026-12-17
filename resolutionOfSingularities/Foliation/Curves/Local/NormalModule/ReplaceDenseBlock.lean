import Foliation.Curves.Local.NormalModule.TopFieldAndLowerRequirements
import Foliation.Curves.Local.NormalModule.ConnectionOnNormalModuleDefs

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

namespace DenseBlockData

variable {F : MonomialFrame K} (S : DenseBlockData F)

def withDenseBlock (z' : Fin S.trdeg → Ω) : DenseBlockData F where
  derivation := S.derivation
  tower := S.tower
  trdeg := S.trdeg
  denseBlock := z'
  flatChart := S.flatChart

end DenseBlockData

end Foliation.Curves.Local.NormalModule

namespace Foliation.Curves.Local.Derivations.TowerChart

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω} {n : ℕ} {z : Fin n → Ω}

def snocOfBlockData (c0 : TowerChart F T) (zd : BlockData Ω n) : TowerChart F (T.snoc z) where
  toBaseChart := c0.toBaseChart
  center p := if h : (p.1 : ℕ) < T.numBlocks then c0.center ⟨⟨p.1, h⟩, Fin.cast (dif_pos h) p.2⟩
         else zd.center (Fin.cast (dif_neg h) p.2)
  radius p := if h : (p.1 : ℕ) < T.numBlocks then c0.radius ⟨⟨p.1, h⟩, Fin.cast (dif_pos h) p.2⟩
    else zd.radius (Fin.cast (dif_neg h) p.2)

end Foliation.Curves.Local.Derivations.TowerChart
