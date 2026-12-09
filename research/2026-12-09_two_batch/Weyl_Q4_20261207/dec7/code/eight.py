"""Check the parallel-restriction count and the two attainable frame controls."""
import json
import numpy as np
from itertools import permutations as permutations_of
from rank_oracle import permutations,groups

def run():
    all_maps=permutations()
    # Fix both zero hyperplanes and the identity linear map between them.
    local=all_maps[(all_maps[:,0]<8) & (all_maps[:,8]>=8)]
    local=local[(local[:,:8] ^ local[:,:1] == np.arange(8)).all(axis=1)]
    pairs={(int(g[0]),int(g[8])^8) for g in local}
    assert len(local)==64 and len(pairs)==64
    extension_pairs=sum(all((u,v) in pairs and (u,w) in pairs for u in range(8))
                        for v,w in permutations_of(range(8),2))
    assert extension_pairs==56
    frames=[]
    for missing in (1,2):
        board=np.zeros((16,16),dtype=bool);board[[0,1,2,4,8],missing:]=True
        maps,hit,_,bounds=groups(board)
        frames.append(dict(first=int(board.sum()),min_first_hits=int(hit.sum(1).min()),
                           unique_signatures=len(bounds)-1,maps=len(maps)))
    assert frames[0]['unique_signatures']==322560 and frames[1]['unique_signatures']<322560
    return dict(pairs_of_disjoint_missing_shifts_ordered=extension_pairs,
                common_restriction_extensions_per_pair=8,forced_block_cells=[56,6,6,6],
                first_needed_if_collision=74,frame_controls=frames)
if __name__=='__main__':print(json.dumps(run(),indent=2))
