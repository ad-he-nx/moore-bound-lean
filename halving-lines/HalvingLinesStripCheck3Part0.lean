module

public import HalvingLinesStripData3

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate3_chunk0 : stripCertificateChunkCheck30 3 stripCertificate3 0 = true := by
  decide +kernel

theorem stripCertificate3_chunk1 : stripCertificateChunkCheck30 3 stripCertificate3 256 = true := by
  decide +kernel

theorem stripCertificate3_chunk2 : stripCertificateChunkCheck30 3 stripCertificate3 512 = true := by
  decide +kernel

theorem stripCertificate3_chunk3 : stripCertificateChunkCheck30 3 stripCertificate3 768 = true := by
  decide +kernel

theorem stripCertificate3_chunk4 : stripCertificateChunkCheck30 3 stripCertificate3 1024 = true := by
  decide +kernel

theorem stripCertificate3_chunk5 : stripCertificateChunkCheck30 3 stripCertificate3 1280 = true := by
  decide +kernel

theorem stripCertificate3_chunk6 : stripCertificateChunkCheck30 3 stripCertificate3 1536 = true := by
  decide +kernel

theorem stripCertificate3_chunk7 : stripCertificateChunkCheck30 3 stripCertificate3 1792 = true := by
  decide +kernel

end HalvingLines
