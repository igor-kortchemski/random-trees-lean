/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopAuxSplitBase
public import BGW.RandomMaps.ScoopAuxSplitTree
public import BGW.RandomMaps.ScoopAuxSplitFill
public import BGW.RandomMaps.ScoopAuxSplitGraph

/-!
# Scooping out a planar map with a boundary

A boundary map is a rooted connected genus-zero rotation system, with no bipartiteness
requirement. Its external face is the face on the right of the root dart. Cutting the vertex
rotation at every external corner splits the map into components with simple boundary, glued at
pinch points. Recording exterior vertices and components gives a plane tree whose contour follows
the external face. The simplified boundary graph is the cactus graph of this tree.
-/

public section
